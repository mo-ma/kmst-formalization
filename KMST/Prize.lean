import KMST.Parameters

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! §§6.5–6.6. Separate the two comparison estimates from the charges to
the returned tree. A single output and frozen balance can be used for
every rooted comparator, even if their overlap charges differ. -/
namespace KMST

structure Comparison (p : Parameters) (U cost prize : Rat) where
  D : Rat
  expected : Rat
  extra : prize - U + p.beta * D ≤ cost
  accounts : prize - U - (1 - p.beta) * D ≤ expected
  negative : p.gamma * expected ≤ cost

structure Pruned (p : Parameters) (U cost prize : Rat) where
  D : Rat
  keptPrize : Rat
  growth : Rat
  ordinary : Rat
  artificial : Rat
  kept : growth ≤ keptPrize - U - (1 - p.beta) * D
  degrees : ordinary ≤ 2 * growth
  expand : artificial ≤ p.alpha * D
  spanning : cost ≤ ordinary + artificial
  subset : keptPrize ≤ prize

variable {p : Parameters} {U C pO H pH : Rat}

theorem Comparison.cancel (c : Comparison p U C pO) (v : p.Valid) :
    pO - U ≤ (1 - p.kappa) * C := by
  obtain ⟨hb, hb'⟩ := v.beta_bounds
  have hg := v.gamma_gt_one
  have hinv : 1 / p.gamma * p.gamma = 1 :=
    Rat.div_mul_cancel (by grind)
  have hsecond : c.expected ≤ (1 / p.gamma) * C := by
    by_cases h : c.expected ≤ (1 / p.gamma) * C
    · exact h
    have h' := Rat.mul_lt_mul_of_pos_left (show 1 / p.gamma * C < c.expected by grind)
      (show 0 < p.gamma by grind)
    have heq : p.gamma * (1 / p.gamma * C) = C := by
      rw [← Rat.mul_assoc, Rat.mul_comm p.gamma, hinv, Rat.one_mul]
    have := c.negative
    grind
  have h₁ := Rat.mul_le_mul_of_nonneg_left c.extra (show 0 ≤ 1 - p.beta by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans c.accounts hsecond) hb
  unfold Parameters.kappa
  grind

theorem Pruned.paid (a : Pruned p U H pH) : H ≤ 2 * (pH - U) := by
  have eq : 2 * (1 - p.beta) = p.alpha := by unfold Parameters.beta; grind
  have h₁ := a.kept
  have h₂ := a.degrees
  have h₃ := a.expand
  have h₄ := a.spanning
  have h₅ := a.subset
  rw [← eq] at h₃
  grind

theorem prize_guarantee (v : p.Valid) (a : Pruned p U H pH)
    (c : Comparison p U C pO) :
    H ≤ 2 * (pH - pO + (1 - p.kappa) * C) := by
  have := c.cancel v
  have := a.paid
  grind

end KMST
