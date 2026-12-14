import KMST.Boost.Failed

namespace KMST.Boost
set_option autoImplicit false

variable {j z t u x y v s b : Rat}

/-- The increment depends on the two premiums only through the small
response and the left premium. -/
def choice (j z t : Rat) :=
  (if j ≤ 200/1000 then S j z t else min (S j z t) (root j z)) / R j

structure Chosen (j z t u v : Rat) : Prop where
  lower : u ≤ v
  cap : v*R j ≤ S j z t
  slack : S j z t-v*R j < room j z v
  positive : 0 < room j z v
  price : u*R j*(j-S j z t) ≤ G z*(v*R j)*(1+(S j z t-v*R j)/room j z v)

namespace Pair

theorem error (h : Pair j z t u) :
    u*R j*(j-S j z t) ≤ (S j z t-G z)*(j-S j z t)+tol := by
  have hi : j-S j z t ≤ 1 := by
    have := h.gw.1
    have := h.bounds.1
    have := h.jhi
    unfold a d at this
    grind
  have pos := Rat.mul_nonneg (show 0 ≤ u-t by have := h.ordered;grind) (Rat.le_of_lt h.r.1)
  have := Rat.mul_le_mul_of_nonneg_left hi pos
  have := h.step h.stepSize
  unfold S at *
  grind

theorem affordable (h : Pair j z t u) (le : v*R j ≤ S j z t) :
    S j z t - v*R j < room j z v := by
  have bound : v ≤ S j z t / R j := Rat.le_of_mul_le_mul_right
    (by rw [Rat.div_mul_cancel (by have := h.r.1;grind)];exact le) h.r.1
  have mono : min v (1/5) ≤ min (S j z t / R j) (1/5) := by
    rw [Rat.min_def,Rat.min_def];split <;> split <;> grind
  have := Rat.mul_le_mul_of_nonneg_right mono (N_nn j)
  have := h.loss
  unfold cut at *
  unfold room
  grind

theorem clipped (h : Pair j z t u) (eq : v*R j = S j z t)
    (good : 1/100000000 < S j z t*S j z t-j*(S j z t-G z)) :
    Chosen j z t u v := by
  have below := h.right
  have cap := (show v*R j ≤ S j z t by rw [eq];exact Rat.le_refl)
  have slack := h.affordable cap
  refine ⟨Rat.le_of_mul_le_mul_right (by grind) h.r.1,cap,slack,by grind,?_⟩
  rw [eq,Rat.sub_self,Rat.div_def,Rat.zero_mul,Rat.add_zero,Rat.mul_one]
  have le := h.error
  unfold tol at le
  grind

theorem interior (h : Pair j z t u) (mid : Middle j z) (eq : v*R j = root j z)
    (low : u*R j < root j z) (high : root j z ≤ S j z t) : Chosen j z t u v := by
  have cap : v*R j ≤ S j z t := by grind
  have slack := h.affordable cap
  have pos : 0 < room j z v := by grind
  refine ⟨Rat.le_of_mul_le_mul_right (by grind) h.r.1,cap,slack,pos,?_⟩
  have clear : G z*(v*R j)*((S j z t-v*R j)/room j z v) = K j z*(S j z t-v*R j) := by
    rw [mid.balance eq,Rat.mul_assoc,Rat.mul_comm (room j z v),Rat.div_mul_cancel (by grind)]
  rw [Rat.mul_add,Rat.mul_one,clear,eq]
  have := mid.square (S j z t)
  have le := h.error
  unfold tol at le
  grind

/-- Claim 14, with the strict slack used after the second filtering step. -/
theorem choose (h : Pair j z t u) : Chosen j z t u (choice j z t) := by
  have nz : R j ≠ 0 := by have := h.r.1;grind
  unfold choice
  split
  · exact h.clipped (Rat.div_mul_cancel nz) (h.low (by assumption))
  · have mid : Middle j z := ⟨h.toRange,by grind⟩
    have low : u*R j < root j z := by have := h.right;grind
    rw [Rat.min_def];split
    · have good : G z < W z := by have := h.bounds;grind
      exact h.clipped (Rat.div_mul_cancel nz) (mid.stop good (by assumption))
    · exact h.interior mid (Rat.div_mul_cancel nz) low (by grind)

end Pair
end KMST.Boost
