import KMST.Boost.Boxes
import KMST.Boost.Bounds

namespace KMST.Boost
set_option autoImplicit false

variable {j z t u x y v s b : Rat}

def den₁ (j z : Rat) := (K j z + G z)*R j + K j z*N j
def den₂ (j z : Rat) := K j z + G z
def y₁ (j z : Rat) := K j z*W z*R j / den₁ j z
def y₂ (j z : Rat) := K j z*(W z-N j/5) / den₂ j z
def root (j z : Rat) := max (y₁ j z) (y₂ j z)

structure Middle (j z : Rat) : Prop extends Range j z where
  lo : 200/1000 ≤ j

namespace Middle

theorem bounds (h : Middle j z) :
    0 < K j z ∧ 0 < G z ∧ 0 < W z ∧ 0 < D j z ∧
    0 < den₁ j z ∧ den₁ j z ≤ 3 ∧ 0 < den₂ j z ∧ den₂ j z ≤ 3 := by
  obtain ⟨gl,gh,wl,wh,_⟩ := h.gw
  obtain ⟨kl,kh,_,_⟩ := h.k h.lo
  obtain ⟨rl,rh⟩ := h.r
  have kpos : 0 < K j z := by grind
  have up : 0 < K j z + G z := by grind
  have := Rat.mul_pos up rl
  have := Rat.mul_nonneg (Rat.le_of_lt kpos) (N_nn j)
  have := Rat.mul_le_mul_of_nonneg_left rh (Rat.le_of_lt up)
  have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt kh) (N_nn j)
  have := h.nhi
  have := Rat.mul_le_mul_of_nonneg_left h.lo (show 0 ≤ G z by grind)
  unfold den₁ den₂ D c
  grind

theorem equations (h : Middle j z) :
    y₁ j z * den₁ j z = K j z*W z*R j ∧
    y₂ j z * den₂ j z = K j z*(W z-N j/5) := by
  obtain ⟨_,_,_,_,p,_,q,_⟩ := h.bounds
  exact ⟨Rat.div_mul_cancel (by grind),Rat.div_mul_cancel (by grind)⟩

theorem same (h : Middle j z) (low : j ≤ 370/1000) : y₂ j z = y₁ j z := by
  obtain ⟨e,f⟩ := h.equations
  obtain ⟨_,_,_,_,p,_,_,_⟩ := h.bounds
  have g := congrArg (· * R j) f
  have eq : y₂ j z * den₁ j z = y₁ j z * den₁ j z := by
    rw [e]
    unfold den₁
    unfold den₂ at g
    rw [N_zero low] at *
    grind
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [eq];exact Rat.le_refl) p)
    (Rat.le_of_mul_le_mul_right (by rw [eq];exact Rat.le_refl) p)

end Middle
end KMST.Boost
