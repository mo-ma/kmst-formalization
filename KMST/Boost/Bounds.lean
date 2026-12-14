import KMST.Boost.Constants

namespace KMST.Boost
set_option autoImplicit false

variable {j z t : Rat}

theorem raw_formula (j : Rat) : raw j*(84765/100000) = A₀*j-2*d-e₀ :=
  Rat.div_mul_cancel (by decide +kernel)

theorem raw_le (j : Rat) : raw j ≤ N j := by rw [N,Rat.max_def];split <;> grind
theorem N_nn (j : Rat) : 0 ≤ N j := by rw [N,Rat.max_def];split <;> grind

theorem N_zero (hi : j ≤ 370/1000) : N j = 0 := by
  have eq := raw_formula j
  unfold A₀ θ d e₀ at eq
  rw [N,Rat.max_def];split <;> grind

theorem Range.nhi (h : Range j z) : N j < 129/1000 := by
  have hi := h.jhi
  have eq := raw_formula j
  unfold a d at hi
  unfold A₀ θ d e₀ at eq
  unfold N
  rw [Rat.max_def];split <;> grind

theorem Range.r (h : Range j z) : 0 < R j ∧ R j ≤ 1 := by
  have := h.jhi
  have := h.jlo
  unfold R
  unfold a d at *
  grind

theorem Range.gw (h : Range j z) :
    316/10000 < G z ∧ G z ≤ 52/1000 ∧ 32/1000 < W z ∧ W z < 69/1000 ∧
    W z < 2*G z ∧ W z - G z ≤ Δ := by
  have := h.zlo
  have := h.zhi
  unfold G W g Δ d κ₀
  grind

theorem Range.k (h : Range j z) (lo : 200/1000 ≤ j) :
    1/10 < K j z ∧ K j z < 1 ∧ 0 < j-c ∧ j < 966/1000 := by
  obtain ⟨l,u,_⟩ := h.gw
  have := h.jhi
  unfold a d at this
  unfold K c
  grind

theorem Range.step (h : Range j z) {t' : Rat} (gap : t' - t ≤ tol) :
    (t'-t)*R j ≤ tol := by
  have := Rat.mul_le_mul_of_nonneg_right gap (Rat.le_of_lt h.r.1)
  exact Rat.le_trans this (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h.r.2
    (by decide +kernel : 0 ≤ tol)) (by rw [Rat.mul_one];exact Rat.le_refl))

end KMST.Boost
