import KMST.Test.Grid
import KMST.History.Account

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth PrizeFlow

def retained (n p : Nat) (h : Labels) (t v : Nat) :=
  if selected (grid n p t) h v then h v else 0

def large (n : Nat) (h : Labels) (v : Nat) :=
  if small n ≤ h v then h v else 0

variable {n p v : Nat} {h : Labels} {vs : List Nat}

theorem single_bound {x : Rat} {f : Nat → Rat} {miss : Nat}
    (hm : miss < p) (others : ∀ t < p, t ≠ miss → f t = x)
    (positive : 0 ≤ f miss) :
    ((p:Rat)-1)*x ≤ total f (List.range p) := by
  let w := fun t => if t = miss then x else (0:Rat)
  have aux : total (fun _ => x) (List.range p) ≤
      total (fun t => f t + w t) (List.range p) := by
    apply sum_le
    intro t ht
    unfold w
    split
    · subst t;grind
    · rw [others _ (List.mem_range.mp ht) (by assumption),Rat.add_zero]
      exact Rat.le_refl
  unfold w at aux
  rw [fixed_sum,List.length_range,total_add,History.once _ List.nodup_range,
    if_pos (List.mem_range.mpr hm)] at aux
  grind

theorem retained_nonneg {t : Nat} (nn : 0 ≤ h v) : 0 ≤ retained n p h t v := by
  unfold retained;split <;> first | assumption | exact Rat.le_refl

theorem retained_sum (hp : 2 ≤ p) (nn : 0 ≤ h v) (hi : h v < magnitude n) :
    ((p:Rat)-1) * large n h v ≤ total (fun t => retained n p h t v) (List.range p) := by
  unfold large
  split
  · next lo =>
    obtain ⟨miss,hm,res⟩ := grid_covers n hp lo hi
    refine single_bound hm ?_ (retained_nonneg nn)
    intro t ht ne
    rw [retained,if_pos (res t ht ne)]
  · rw [Rat.mul_zero];exact total_nonneg (fun _ _ => retained_nonneg nn)

theorem shifted (hp : 2 ≤ p) (nn : ∀ v ∈ vs, 0 ≤ h v)
    (hi : ∀ v ∈ vs, h v < magnitude n) {cost : Rat}
    (paid : ∀ t < p, rate * total h (vs.filter (selected (grid n p t) h)) ≤ cost) :
    rate * ((p:Rat)-1) * total (large n h) vs ≤ (p:Rat) * cost := by
  have le : ((p:Rat)-1) * total (large n h) vs ≤
      total (fun t => total (retained n p h t) vs) (List.range p) := by
    rw [History.exchange,← total_mul]
    exact sum_le (fun v hv => retained_sum hp (nn v hv) (hi v hv))
  rw [Rat.mul_assoc]
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left le (Rat.le_of_lt rate_pos)) ?_
  rw [← total_mul]
  have eq : (p:Rat) * cost = total (fun _ => cost) (List.range p) := by
    rw [fixed_sum,List.length_range]
  rw [eq]
  apply sum_le
  intro t ht
  have due := paid t (List.mem_range.mp ht)
  rw [filter_total] at due
  exact due

def period : Nat := shiftsCount
def middle : Rat := explicit.gamma + explicit.xi / 2

theorem period_ge : 2 ≤ period := shifts_ge
theorem middle_pos : 0 < middle := by have := parameters_valid.gamma_gt_one;have := xi_pos;unfold middle;grind
theorem coverage_margin : (period:Rat)*middle ≤ rate*((period:Rat)-1) := by
  have eq : ((period:Rat) * (rate-middle)) = 5 := by
    unfold period rate middle reward Parameters.gamma
    rw [shifts_eq]
    have := resolution_xi
    rw [show 10 * (resolution:Rat) * (explicit.alpha-2*explicit.xi-explicit.xi-
      (explicit.alpha-4*explicit.xi+explicit.xi/2)) = 5*((resolution:Rat)*explicit.xi) by grind,
      resolution_xi,Rat.mul_one]
  have : rate ≤ 2 := by have := reward_le;have := xi_pos;unfold rate;grind
  grind

theorem shifted_bound (nn : ∀ v ∈ vs, 0 ≤ h v)
    (hi : ∀ v ∈ vs, h v < magnitude n) {cost : Rat}
    (paid : ∀ t < period, rate * total h (vs.filter (selected (grid n period t) h)) ≤ cost) :
    middle * total (large n h) vs ≤ cost := by
  have pos : 0 ≤ total (large n h) vs := by
    apply total_nonneg
    intro v hv
    unfold large
    split
    · exact nn _ hv
    · exact Rat.le_refl
  apply Rat.le_of_mul_le_mul_left _ (show (0:Rat) < period by have := shifts_eq;have := resolution_rat;unfold period;grind)
  rw [← Rat.mul_assoc]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right coverage_margin pos)
    (shifted period_ge nn hi paid)

end KMST.Test
