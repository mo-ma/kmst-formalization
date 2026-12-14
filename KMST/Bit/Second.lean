import KMST.Bit.First
import KMST.Second.Interpolate

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Sizes for the purchased graph and the simultaneous bisection.
The fixed parcel set may be arbitrary. A parallel copy of an ordinary
edge at parameter zero adds no precision to its ordinary price. -/
namespace KMST.Bit
open Growth Param Purchase

variable {N n m l k : Nat} {i j : Input} {B a x : Rat} {H : Tree} {e : Edge}

theorem network_edge (done moving : List Parcel) (cost : ∀ e ∈ i.G.edges, Small n e.weight)
    (fee : Small m a) (he : e ∈ (network i done moving a).G.edges) :
    Small (m+n) e.weight := by
  rcases List.mem_append.mp he with old|made
  · exact (cost _ old).mono (Nat.le_add_left _ _)
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp made
  have orig := cost _ hf
  simp only [alter]
  split
  · unfold Purchase.amount
    split
    · exact .zero _
    split
    · exact fee.mul orig
    · exact orig.mono (Nat.le_add_left _ _)
  · exact .zero _

theorem purchased_edge (h : Source N i) (he : e ∈ (Second.boughtGraph i B H).G.edges) :
    Small (metricBits N) e.weight := by
  have le := network_edge (pieces i B H) [] h.edges (Small.zero 0) he
  rw [Nat.zero_add] at le;exact le

theorem purchased_length (h : Source N i) (B : Rat) (H : Tree) :
    (Second.boughtGraph i B H).G.edges.length ≤ N^2 + N^2 := by
  simp only [Second.boughtGraph,Purchase.enabled,network,List.length_append,List.length_map]
  exact Nat.add_le_add h.length h.length

def systemBits (n l : Nat) := (l+4) * (2*(n+1))

theorem precision_cap {p u : Search.Form} (len : i.G.edges.length ≤ l)
    (cost : ∀ e ∈ i.G.edges, Small n e.weight) (pa : Small n p.base) (pb : Small n p.slope)
    (ua : Small n u.base) (ub : Small n u.slope) :
    precision i p u ≤ systemBits n l := by
  have fit : ∀ x ∈ data i p u, Small n x := by
    intro x hx
    simp only [data,List.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|rfl|mem
    · exact pa
    · exact pb
    · exact ua
    · exact ub
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    exact cost _ he
  apply Nat.le_trans (data_size fit)
  apply Nat.mul_le_mul_right
  simp only [data,List.length_cons,List.length_map]
  omega

def coeff (N : Nat) := (factorBits+1) + guessBits N + priceBits N + metricBits N

def oneSystem (N : Nat) := systemBits (coeff N) (N^2+N^2)
def secondBits (N : Nat) := oneSystem N + oneSystem N
def secondRounds (N : Nat) := Search.rounds (secondBits N) N
def secondPrice (N : Nat) := priceBits N + (coeff N + secondRounds N) + 1

theorem slope (price : Small (priceBits N) i.price) (sb : Small (guessBits N) B) :
    Small (coeff N) (Second.line i.price B).slope := by
  exact (sb.upper.sub price).mono (by unfold coeff;omega)

theorem second_size (h : Source N i) (price : Small (priceBits N) i.price)
    (sb : Small (guessBits N) B) (H : Tree) :
    Second.prec i (Second.boughtGraph i B H) B ≤ secondBits N := by
  have cap (j : Input) (len : j.G.edges.length ≤ N^2+N^2)
      (edge : ∀ e ∈ j.G.edges, Small (metricBits N) e.weight) :
      precision j (Second.line i.price B) (First.cutoff B) ≤ oneSystem N :=
    precision_cap len (fun _ he => (edge _ he).mono (by unfold coeff;omega))
      (price.mono (by unfold coeff;omega)) (slope price sb)
      (sb.threshold.mono (by unfold coeff;omega)) (.zero _)
  exact Nat.add_le_add (cap _ (Nat.le_trans h.length (Nat.le_add_right _ _)) h.edges)
    (cap _ (purchased_length h B H) (fun _ he => purchased_edge h he))

theorem second_search (h : Source N i) (price : Small (priceBits N) i.price)
    (sb : Small (guessBits N) B) (H : Tree) (k : Nat) :
    let j := Second.boughtGraph i B H
    let r := Second.bracket i j B k
    let z := Second.boundary i j B k r
    r.calls ≤ secondRounds N ∧ Small (secondRounds N) r.lo ∧ Small (secondRounds N) r.hi ∧
      Small (secondRounds N) z ∧ Small (secondPrice N) (point i (Second.line i.price B) z).price := by
  intro j r z
  let n := Search.rounds (Second.prec i j B) i.G.n
  have le : n ≤ secondRounds N := rounds_mono (second_size h price sb H) h.vertices
  have br : Bracket n r := bisect_spec (Second.ask i j B k) _
  have fit : Small n z := br.intersection (Second.system_weak i j B k r.hi)
    (Second.system_size (i := i) (j := j) rfl B k r.hi) (by unfold n Search.rounds;omega)
  refine ⟨Nat.le_trans (Nat.le_of_eq br.calls) le,br.low.small.mono le,
    br.high.small.mono le,fit.mono le,point_price ?_⟩
  exact price.add ((slope price sb).mul (fit.mono le))

end KMST.Bit
