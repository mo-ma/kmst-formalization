import KMST.Test.Negative

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A common grid for the old and new labels. All indices and powers use
natural numbers. Keep the shift period symbolic in the grid proofs. -/
namespace KMST.Test
open Growth PrizeFlow

def magnitude (n : Nat) := base ^ n
def small (n : Nat) := (base * magnitude n * magnitude n)⁻¹
def level (n p j : Nat) := small n * (base ^ p)⁻¹ * base ^ j
def topIndex (n p : Nat) := p + (1+n+n+n)

theorem base_pos : 0 < base := by have := base_hi;grind
theorem magnitude_pos (n : Nat) : 0 < magnitude n := Rat.pow_pos base_pos

theorem magnitude_ge (n : Nat) : ((2^n : Nat) : Rat) ≤ magnitude n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [Nat.pow_succ,Rat.natCast_mul]
    unfold magnitude
    rw [Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih (by decide +kernel))
      (Rat.mul_le_mul_of_nonneg_left radix_ge (Rat.le_of_lt (magnitude_pos n)))

theorem small_pos (n : Nat) : 0 < small n :=
  Rat.inv_pos.mpr (Rat.mul_pos (Rat.mul_pos base_pos (magnitude_pos n)) (magnitude_pos n))

theorem small_cancel (n : Nat) : small n * (base * magnitude n * magnitude n) = 1 := by
  have := Rat.mul_pos (Rat.mul_pos base_pos (magnitude_pos n)) (magnitude_pos n)
  exact Rat.inv_mul_cancel _ (by grind)

theorem level_pos (n p j : Nat) : 0 < level n p j :=
  Rat.mul_pos (Rat.mul_pos (small_pos n) (Rat.inv_pos.mpr (magnitude_pos p)))
    (magnitude_pos j)

theorem level_start (n p : Nat) : level n p p = small n := by
  have hp : 0 < base ^ p := magnitude_pos p
  unfold level
  rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (show base ^ p ≠ 0 by grind),Rat.mul_one]

theorem level_add (n p j k : Nat) : level n p (j+k) = level n p j * base ^ k := by
  induction k with
  | zero => rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
  | succ k ih =>
    rw [← Nat.add_assoc,show level n p (j+k+1) = level n p (j+k)*base by
      unfold level;rw [Rat.pow_succ,← Rat.mul_assoc],ih,Rat.pow_succ base k,Rat.mul_assoc]

theorem level_next (n p j : Nat) : level n p (j+1) = base * level n p j := by
  rw [level_add,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.mul_comm]

theorem level_end (n p : Nat) : level n p (topIndex n p) = magnitude n := by
  rw [topIndex,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,
    level_add _ _ _ n,level_add _ _ _ n,level_add _ _ _ n,level_next,level_start]
  change base * small n * magnitude n * magnitude n * magnitude n = _
  rw [show base * small n * magnitude n * magnitude n =
    small n * (base * magnitude n * magnitude n) by grind,small_cancel,Rat.one_mul]

theorem level_lt (n p j : Nat) : level n p j < level n p (j+1) := by
  rw [level_next]
  have le := Rat.mul_lt_mul_of_pos_right base_hi (level_pos n p j)
  rw [Rat.one_mul] at le
  exact le

theorem level_mono (n p : Nat) {j k : Nat} (le : j ≤ k) : level n p j ≤ level n p k := by
  induction le with
  | refl => exact Rat.le_refl
  | step _ ih => exact Rat.le_trans ih (Rat.le_of_lt (level_lt _ _ _))

theorem cell (n p : Nat) {x : Rat} (lo : small n ≤ x) (hi : x < magnitude n) :
    ∃ j, p ≤ j ∧ j < topIndex n p ∧ level n p j ≤ x ∧ x < level n p (j+1) := by
  have aux (k : Nat) (pk : p ≤ k) (up : x < level n p k) :
      ∃ j, p ≤ j ∧ j < k ∧ level n p j ≤ x ∧ x < level n p (j+1) := by
    induction pk with
    | refl => rw [level_start] at up;grind
    | @step k le ih =>
      by_cases h : x < level n p k
      · obtain ⟨j,a,b,c,d⟩ := ih h
        exact ⟨j,a,by omega,c,d⟩
      exact ⟨k,le,Nat.lt_succ_self _,by grind,up⟩
  exact aux _ (by unfold topIndex;omega) (by rw [level_end];exact hi)

end KMST.Test
