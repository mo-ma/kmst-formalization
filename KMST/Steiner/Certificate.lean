import KMST.Steiner.Comparison

namespace KMST.Steiner.Recovery
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

/-- A bound on the saving for each small block gives an additive bound on the
cost of the current network. Include the empty block to account for old cycles. -/
theorem rent_bound {G : Graph} {X : List Nat} {u : Nat} {A : Net} {δ : Rat}
    (conn : Connected G) (valid : X ⊆ List.range G.n) (root : u ∈ X)
    (good : Good G X A) (cov : Covers X A) (ord : Ordered (toll G A) A)
    (nn : 0 ≤ δ)
    (stable : ∀ B, Small G X levels B → saving (toll G A) A B ≤ phi G B + δ)
    {J : Tree} (tree : Builds G J.vertices J.edges) (cover : X ⊆ J.vertices) :
    rent G A ≤ rho * J.cost + (↑G.n + 1) * δ := by
  obtain ⟨bs, num, small, span, budget⟩ := comparison conn valid root tree cover
  have blocks : ∀ B ∈ bs, Good G X B := fun B h r hr => ((small B h).2 r hr).1
  have h := complete_gain (fun r _ => toll_nn G A r) ord good cov blocks span
  rw [all_paid] at h
  have bound := sum_le (xs := bs) (f := saving (toll G A) A) (g := fun B => phi G B + δ)
    (fun B hb => stable B (small B hb))
  rw [total_add, total_const] at bound
  have empty := stable [] (by simp [Small])
  rw [phi_empty] at empty
  have size := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr num) nn
  grind

/-- At this tolerance the extracted tree meets the exact interface factor. -/
theorem stable_tree {G : Graph} {X : List Nat} {u : Nat} {A : Net} {δ : Rat}
    (conn : Connected G) (valid : X ⊆ List.range G.n) (root : u ∈ X)
    (good : Good G X A) (cov : Covers X A) (ord : Ordered (toll G A) A)
    (nn : 0 ≤ δ) (cap : 69320 * ((↑G.n + 1) * δ) ≤ rent G A)
    (stable : ∀ B, Small G X levels B → saving (toll G A) A B ≤ phi G B + δ) :
    let t := extract G u A
    Builds G t.vertices t.edges ∧ X ⊆ t.vertices ∧
      ∀ J : Tree, Builds G J.vertices J.edges → X ⊆ J.vertices → t.cost ≤ Boost.σ * J.cost := by
  obtain ⟨tree, covers, cost⟩ := extract_spec conn (List.mem_range.mp (valid root)) root good cov
  refine ⟨tree, covers, ?_⟩
  intro J built inc
  have le := rent_bound conn valid root good cov ord nn stable built inc
  have scale : 69319 * Boost.σ = 69320 * rho := by decide +kernel
  apply Rat.le_trans cost
  apply Rat.le_of_mul_le_mul_left _ (by decide +kernel : (0:Rat) < 69319)
  rw [← Rat.mul_assoc, scale, Rat.mul_assoc]
  grind

end KMST.Steiner.Recovery
