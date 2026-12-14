import KMST.Bit.Second
import KMST.Moving.Solve

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A moving segment can start directly at the purchase price or after
the simultaneous search. Both cases use the same polynomial. -/
namespace KMST.Bit
open Growth Param Purchase

variable {N k : Nat} {i : Input} {g : Moving.Segment} {x : Rat}

def movingCoeff (N : Nat) := metricBits N + secondPrice N
def movingBits (N : Nat) := systemBits (movingCoeff N) (N^2)
def movingRounds (N : Nat) := Search.rounds (movingBits N) N

theorem prior_price (p : Small (priceBits N) x) : Small (secondPrice N) x :=
  p.mono (by unfold secondPrice;omega)

theorem moving_size (h : Source N g.input) (price : Small (secondPrice N) g.input.price) :
    Moving.digitsFor g ≤ movingBits N :=
  precision_cap h.length (fun _ he => (h.edges _ he).mono (Nat.le_add_right _ _))
    (price.mono (Nat.le_add_left _ _)) (.zero _) (.zero _) (.zero _)

theorem moving_search (h : Source N g.input) (price : Small (secondPrice N) g.input.price)
    (k : Nat) :
    let r := Moving.bracket g k
    let z := (Moving.boundary g r).1
    r.calls ≤ movingRounds N ∧ Small (movingRounds N) r.lo ∧ Small (movingRounds N) r.hi ∧
      Small (movingRounds N) z ∧
      ∀ e ∈ (g.atFee z).G.edges, Small (movingRounds N + metricBits N) e.weight := by
  intro r z
  let n := Search.rounds (Moving.digitsFor g) g.input.G.n
  have le : n ≤ movingRounds N := rounds_mono (moving_size h price) h.vertices
  have br : Bracket n r := bisect_spec (Moving.ask g k (First.size (g.atFee 0))) _
  have fit : Small n z := br.intersection (Search.constraints _ _)
    (Moving.sized g r.hi) (by unfold n Search.rounds;omega)
  exact ⟨Nat.le_trans (Nat.le_of_eq br.calls) le,br.low.small.mono le,
    br.high.small.mono le,fit.mono le,fun _ he =>
      network_edge g.done g.moving h.edges (fit.mono le) he⟩

def rowLimit (N : Nat) :=
  let m := N^2+N^2+N
  4*(2*N*(m+m^2)+1)

theorem per_cap {n l : Nat} (num : n ≤ N) (len : l ≤ N^2+N^2) :
    l+n+(l+n)^2 ≤ N^2+N^2+N+(N^2+N^2+N)^2 :=
  Nat.add_le_add (Nat.add_le_add len num) (Nat.pow_le_pow_left (Nat.add_le_add len num) _)

theorem row_cap (num : i.G.n ≤ N) (len : i.G.edges.length ≤ N^2+N^2)
    (p u : Search.Form) (k : Nat) (x : Rat) :
    (Search.rows x (tests i p u k x)).length ≤ rowLimit N / 2 := by
  refine Nat.le_trans (rows_count i p u k x) ?_
  rw [expense]
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 num) (per_cap num len)
  unfold rowLimit;dsimp only;omega

theorem second_rows (h : Source N i) (H : Tree) (B : Rat) (k : Nat) (x : Rat) :
    (Second.system i (Second.boughtGraph i B H) B k x).length ≤ rowLimit N := by
  dsimp only [Second.system]
  rw [List.length_append]
  have a := row_cap (i := i) h.vertices (Nat.le_trans h.length (Nat.le_add_right _ (N^2)))
    (Second.line i.price B) (First.cutoff B) k x
  have b := row_cap (i := Second.boughtGraph i B H) h.vertices (purchased_length h B H)
    (Second.line i.price B) (First.cutoff B) k x
  omega

theorem moving_rows (h : Source N g.input) (x : Rat) :
    (Moving.system g x).length ≤ rowLimit N := by
  refine Nat.le_trans (Moving.rows_count g x) ?_
  rw [Moving.allowance_eq]
  have first := per_cap h.vertices (Nat.le_trans h.length (Nat.le_add_right _ (N^2)))
  have second := per_cap h.vertices (Nat.add_le_add h.length h.length)
  have cap := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h.vertices) (Nat.add_le_add first second)
  rw [Nat.mul_add (2*N) (N^2+N^2+N+(N^2+N^2+N)^2)] at cap
  unfold rowLimit
  dsimp only
  omega

end KMST.Bit
