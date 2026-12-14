import KMST.Bit.Bisect
import KMST.Bridge.First

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Bit
open Growth Param Driver

variable {G : Graph} {R A : List Nat} {k d N m n : Nat} {B z x : Rat} {i : Input}

def firstRounds (N : Nat) := Search.rounds (firstBits N) N
def priceBits (N : Nat) := firstRounds N + (factorBits + guessBits N)

/-- Any key reaching the purchase branch passes a dyadic sample and a
bounded rational parameter, independently of the validity of the guess. -/
theorem purchase_parameters (hit : First.sweep i B k = .purchase z x) :
    let n := Search.rounds (First.digitsFor i B) i.G.n
    Small n z ∧ Small n x := by
  let n := Search.rounds (First.digitsFor i B) i.G.n
  let q := First.query i B k
  let r := Search.bisect q n 0 1
  have br : Bracket n r := bisect_spec q n
  have hi : Search.weak (First.constraintsAt i B k r.hi) r.hi := Search.constraints _ _
  have fit : Small n (First.resolve i B k r).1 :=
    br.intersection hi (tests_sized (input_room i (First.priceLine B) (First.cutoff B)) k _)
      (by unfold n Search.rounds First.digitsFor;omega)
  have casesFirst : First.first i B k (First.digitsFor i B) = .purchase ∨
      (∃ t, First.first i B k (First.digitsFor i B) = .answer t) ∨
      First.first i B k (First.digitsFor i B) = .bracket r := by
    dsimp only [First.first]
    split
    · exact .inl rfl
    split
    · exact .inr (.inl ⟨_,rfl⟩)
    exact .inr (.inr rfl)
  unfold First.sweep First.search at hit
  rcases casesFirst with eq|⟨_,eq⟩|eq <;> rw [eq] at hit
  · cases hit;exact ⟨.zero _,.zero _⟩
  · contradiction
  · dsimp only at hit
    split at hit
    · contradiction
    cases hit
    exact ⟨fit,br.low.small⟩

theorem point_price {p : Search.Form} (a : Small n (p.eval x)) :
    Small n (point i p x).price := by
  change Small n (if 0 ≤ p.eval x then p.eval x else 0)
  split
  · exact a
  · exact .zero _

/-- Numerical data that enter the prize solver. -/
structure Source (N : Nat) (i : Input) : Prop where
  vertices : i.G.n ≤ N
  length : i.G.edges.length ≤ N^2
  edges : ∀ e ∈ i.G.edges, Small (metricBits N) e.weight

theorem closure_source (k : Nat) (conn : Connected G)
    (reg : Metric.Region G R) (eq : i.G = Metric.closure G R) :
    Source (bits (G.encode k)) i := by
  obtain ⟨a,b⟩ := closure_size k conn reg
  rw [← eq] at a b
  refine ⟨a,b,?_⟩
  intro e he
  exact closure_edge k conn reg (List.mem_append_left _ (by rw [← eq];exact he))

theorem Source.reprice (src : Source N i) (p : Search.Form) (x : Rat) :
    Source N (point i p x) := ⟨src.vertices,src.length,src.edges⟩

theorem purchase_input (conn : Connected G) (mem : (B,A) ∈ keys G.n (bits (G.encode k)) d)
    (reg : Metric.Region G R) (eq : i.G = Metric.closure G R)
    (hit : First.sweep i B k = .purchase z x) :
    let N := bits (G.encode k)
    let u := point i (First.priceLine B) z
    Source N u ∧ Small (priceBits N) u.price ∧
    Small (firstRounds N) z ∧ Small (firstRounds N) x := by
  obtain ⟨sz,num⟩ := first_input conn mem reg eq
  have bound := rounds_mono sz num
  obtain ⟨p,q⟩ := purchase_parameters hit
  refine ⟨(closure_source k conn reg eq).reprice _ _,point_price ?_,p.mono bound,q.mono bound⟩
  rw [First.line_eval]
  exact (p.mono bound).mul (guess mem).upper

end KMST.Bit
