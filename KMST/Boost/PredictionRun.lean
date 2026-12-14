import KMST.Boost.PairOfTrees

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {X : List Nat} {a b c : Nat → Nat} {u v w : Nat}
    {S R : State} {i : Input}

def bare (i : Input) : Input := {i with required := []}

def payment (i : Input) (vs : List Nat) (v : Nat) :=
  3/2 * (if v ∈ outside i vs then mass (run i).trace (owner i v) else 0)

@[reducible] def budget (i : Input) (vs : List Nat) : Funding where
  amount := fun _ => payment i vs
  nonneg := by
    intro _ v
    unfold payment
    apply Rat.mul_nonneg (by decide +kernel : (0:Rat) ≤ 3/2)
    split
    · exact mass_nonneg (run_spec i).1.dual.positive _
    · exact Rat.le_refl

def repair (solve : Steiner) : Repair := fun i vs =>
  letI : Funding := budget i vs
  (first (bare i),second solve (bare i))

theorem filter_sum (X Y : List Nat) (g : Nat → Rat) :
    total (fun v => if v ∈ Y then g v else 0) X =
      total g (X.filter fun v => decide (v ∈ Y)) := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    by_cases h : x ∈ Y <;> simp [total,h,ih,Rat.zero_add]

theorem debt_eq (i : Input) (vs : List Nat) (t : Tree) :
    debt (f := budget i vs) (bare i) t.vertices = 3/2*penalty i vs t := by
  let xs := (missingNodes i t.vertices).filter (fun w => decide (w ∈ outside i vs))
  have nd : xs.Nodup := (missing_nd i t.vertices).sublist List.filter_sublist
  change total (fun v => 3/2 * (if v ∈ outside i vs then mass (run i).trace (owner i v) else 0))
    (missingNodes i t.vertices) = _
  rw [total_mul,filter_sum,paid_sum i _ nd]
  apply congrArg (fun y : Rat => 3/2*y)
  have same (x : Site × Rat) (hx : x ∈ (run i).trace) :
      x.1.owner ∈ xs ↔ x.1.owner ∈ outside i (off vs t.vertices) := by
    have mem := (run_spec i).1.dual.index x hx
    simp only [xs,List.mem_filter,decide_eq_true_eq,missing_iff,outside,off]
    grind
  change mass (run i).trace (assigned i xs) =
      mass (run i).trace (assigned i (outside i (off vs t.vertices)))
  apply Rat.le_antisymm <;> apply mass_mono (run_spec i).1.dual.positive <;>
    intro x hx h <;> simpa only [assigned,same x hx] using h

theorem prediction {solve : Steiner} (spec : ApproxSteiner solve) : PredictionLemma (repair solve) := by
  intro i vs conn full _
  let j := bare i
  have valid : j.fixed ⊆ j.vertices := List.cons_subset.mpr ⟨List.mem_range.mpr i.validRoot,List.nil_subset _⟩
  letI : Funding := budget i vs
  have one := first_tree (i := j) conn valid
  have two := second_tree (i := j) spec conn full
  refine ⟨one.1,two.1,?_⟩
  intro P hp
  have fixed : j.fixed ⊆ P.vertices := List.cons_subset.mpr ⟨hp.2,List.nil_subset _⟩
  have le := combined (i := j) (P := P) spec conn full valid hp.1 fixed
  dsimp only [j] at le
  rw [debt_eq,debt_eq,debt_eq] at le
  change (first j).cost/2 + 3/2*penalty i vs (first j) +
      3/2*((second solve j).cost/2 + penalty i vs (second solve j)) ≤ _
  unfold comparisonCost
  unfold j
  grind

theorem approximation {solve : Steiner} (spec : ApproxSteiner solve)
    {G : Graph} {k : Nat} (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    let t := algorithm (repair solve) G k
    Builds G t.vertices t.edges ∧ t.vertices.length = k ∧
      ∀ u : Tree, Builds G u.vertices u.edges → u.vertices.length = k →
        100000*t.cost ≤ 193135*u.cost :=
  approximation_193135 (prediction spec).bound conn pos cap

end KMST.Boost.Predicted
