import KMST.Test.Average

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The grid depends only on the metric input, even when labels are
arbitrarily small rationals. Pay for all discarded labels together
using a lower bound on any positive tree cost. -/
namespace KMST.Test
open Growth PrizeFlow

def precision (G : Graph) := bits (G.encode 0)

variable {G : Graph} {t : Tree} {vs : List Nat} {n : Nat} {h : Labels}

theorem magnitude_size (G : Graph) : (G.n:Rat) ≤ magnitude (precision G) :=
  Rat.le_trans (Rat.natCast_le_natCast.mpr (Nat.le_of_lt
    (word_bound (xs := G.encode 0) List.mem_cons_self))) (magnitude_ge _)

theorem cost_minimum (tree : Builds G t.vertices t.edges) (gt : 0 < t.cost) :
    1 ≤ t.cost * magnitude (precision G) := by
  have exists_edge : ∃ e ∈ t.edges, 0 < e.weight := by
    apply Classical.byContradiction
    intro no
    have zero : t.cost = 0 := by
      apply total_zero
      intro e he
      have nn := e.nonneg
      have ng : ¬ 0 < e.weight := fun h => no ⟨e,he,h⟩
      grind
    grind
  obtain ⟨e,he,pos⟩ := exists_edge
  have le := (edge_bounds (tree.in_graph he) 0).2 pos
  exact Rat.le_trans le (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (magnitude_ge _) e.nonneg)
    (Rat.mul_le_mul_of_nonneg_right (edge_le_total he) (Rat.le_of_lt (magnitude_pos _))))

theorem discard_sum (n : Nat) (h : Labels) (vs : List Nat) :
    total h vs ≤ total (large n h) vs + (vs.length : Rat) * small n := by
  rw [← fixed_sum,← total_add]
  apply sum_le
  intro v _
  have := small_pos n
  unfold large
  split <;> grind

theorem discard_cost (tree : Builds G t.vertices t.edges) (gt : 0 < t.cost) :
    base * ((t.vertices.length : Rat) * small (precision G)) ≤ t.cost := by
  let n := precision G
  have len : t.vertices.length ≤ G.n := by
    have le := length_subset (ys := List.range G.n) tree.distinct
      (fun _ hu => List.mem_range.mpr (tree.valid _ hu))
    rw [List.length_range] at le
    exact le
  have size := Rat.le_trans (Rat.natCast_le_natCast.mpr len) (magnitude_size G)
  have bound : base * (magnitude n * small n) ≤ t.cost := by
    apply Rat.le_of_mul_le_mul_left _ (magnitude_pos n)
    rw [show magnitude n * (base * (magnitude n * small n)) =
      small n * (base * magnitude n * magnitude n) by grind,small_cancel,Rat.mul_comm]
    exact cost_minimum tree gt
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_right size (Rat.le_of_lt (small_pos _))) (Rat.le_of_lt base_pos)) bound

private theorem assemble {b m g x y z c : Rat}
    (bp : 0 < b) (mp : 0 < m) (gp : 0 < g) (nn : 0 ≤ c)
    (margin : g*(b+m) ≤ b*m) (labels : x ≤ y+z) (hi : m*y ≤ c) (lo : b*z ≤ c) :
    g*x ≤ c := by
  have a := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt bp)
  have d := Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt mp)
  have bound : b*m*x ≤ (b+m)*c := by
    have le := Rat.mul_le_mul_of_nonneg_left labels (Rat.le_of_lt (Rat.mul_pos bp mp))
    rw [Rat.mul_add] at le
    rw [show (b+m)*c = b*c+m*c by grind]
    rw [← Rat.mul_assoc] at a
    rw [show m*(b*z) = b*m*z by grind] at d
    grind
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos bp mp)
  rw [show b*m*(g*x) = g*(b*m*x) by grind]
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt gp)) ?_
  rw [← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right margin nn

theorem full_bound (tree : Builds G t.vertices t.edges) (gt : 0 < t.cost)
    (hi : middle * total (large (precision G) h) t.vertices ≤ t.cost) :
    explicit.gamma * total h t.vertices ≤ t.cost :=
  assemble base_pos middle_pos (by have := parameters_valid.gamma_gt_one;grind) t.nonneg (by
    have hi : middle ≤ 2 := by
      have := parameters_valid.alphaHi
      have := xi_pos
      unfold middle Parameters.gamma
      grind
    have up : explicit.gamma ≤ 2 := by unfold middle at hi;have := xi_pos;grind
    have a := Rat.mul_le_mul_of_nonneg_right up (Rat.le_of_lt middle_pos)
    have b := resolution_rat
    have c : base * explicit.xi = 10000 * resolution := by rw [Rat.mul_comm];exact radix_margin
    unfold middle at *
    grind)
    (discard_sum _ _ _) hi (discard_cost tree gt)

end KMST.Test
