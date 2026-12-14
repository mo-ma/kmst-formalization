import KMST.Graph
import KMST.Reduction
import KMST.Interpolation

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! From a correct guess to the cheapest feasible reconstructed tree.
The selection function sees only the candidates, never an optimum. -/
namespace KMST

/-- A witness for one of the candidates, relative to an optimal cost C. -/
inductive Witness (C out : Rat) : Prop where
  | zero (free : out = 0)
  | fromRun {B L aug paid metric : Rat}
      (guess : Guess explicit B C) (exit : Exit explicit B C L aug paid)
      (interpolate : SizeCost aug (rho explicit B) metric)
      (restore : out ≤ metric + paid)

theorem Witness.bound {C out : Rat} (w : Witness C out) (hc : 0 ≤ C) :
    out ≤ target * C := by
  cases w with
  | zero free => rw [free]; exact Rat.mul_nonneg target_nn hc
  | fromRun g e hi hr =>
    exact one_purchase_194281 g e (hi.bound (g.errors parameters_valid).1) hr

/-- The second result counts cost comparisons, not machine instructions. -/
def choose (first : Tree) : List Tree → Tree × Nat
  | [] => (first, 0)
  | x :: xs =>
    let rest := choose x xs
    (if first.cost ≤ rest.1.cost then first else rest.1, rest.2 + 1)

theorem choose_spec (x : Tree) (xs : List Tree) :
    (choose x xs).1 ∈ x :: xs ∧
    (∀ y ∈ x :: xs, (choose x xs).1.cost ≤ y.cost) ∧
    (choose x xs).2 = xs.length := by
  induction xs generalizing x with
  | nil => simp [choose]
  | cons z zs ih =>
    obtain ⟨mem, best, count⟩ := ih z
    simp only [choose, List.length_cons, count]
    split
    · refine ⟨by simp, ?_, trivial⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Rat.le_refl
      · exact Rat.le_trans (by assumption) (best _ hy)
    · refine ⟨List.mem_cons_of_mem _ mem, ?_, trivial⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · grind
      · exact best _ hy

def Approx (G : Graph) (k : Nat) (t : Tree) : Prop :=
  Feasible G k t ∧ ∀ s, Feasible G k s → t.cost ≤ target * s.cost

/-- The candidate generator must supply feasible outputs, including at least
one certified candidate for an optimum. The witness is proof data only. -/
structure Candidates (G : Graph) (k : Nat) (first : Tree) (rest : List Tree) : Prop where
  valid : ∀ s ∈ first :: rest, Feasible G k s
  coverage : ∀ opt, Optimal G k opt → ∃ s ∈ first :: rest, Witness opt.cost s.cost

theorem selected_194281 {G : Graph} {k : Nat} {x : Tree} {xs : List Tree}
    (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n)
    (gen : Candidates G k x xs) : Approx G k (choose x xs).1 := by
  obtain ⟨opt, ho⟩ := exists_optimal conn pos cap
  obtain ⟨s, hs, hw⟩ := gen.coverage opt ho
  obtain ⟨mem, best, _⟩ := choose_spec x xs
  refine ⟨gen.valid _ mem, ?_⟩
  intro y hy
  exact Rat.le_trans (best s hs) (Rat.le_trans (hw.bound opt.nonneg)
    (Rat.mul_le_mul_of_nonneg_left (ho.2 y hy) target_nn))

end KMST
