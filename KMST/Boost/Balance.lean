import KMST.Boost.Margin

namespace KMST.Boost
set_option autoImplicit false

variable {j z t u x y v s b : Rat}

def room (j z v : Rat) := W z - v*R j - min v (1/5)*N j

private theorem shift {k g w n r a b : Rat} (p : 0 < r) (kn : 0 ≤ k*n)
    (d₁ : 0 ≤ (k+g)*r + k*n) (d₂ : 0 ≤ k+g)
    (e₁ : a*((k+g)*r+k*n) = k*w*r)
    (e₂ : b*(k+g) = k*(w-n/5))
    (eq : v*r = max a b) :
    g*(v*r) = k*(w-v*r-min v (1/5)*n) := by
  have bounds : a ≤ v*r ∧ b ≤ v*r := by rw [eq,Rat.max_def];split <;> grind
  have first := Rat.mul_le_mul_of_nonneg_right bounds.1 d₁
  have second := Rat.mul_le_mul_of_nonneg_right bounds.2 d₂
  have l : k*(w-v*r-v*n) ≤ g*(v*r) := Rat.le_of_mul_le_mul_right (by grind) p
  have right : k*(w-v*r-1/5*n) ≤ g*(v*r) := by grind
  have inv : g*(v*r) = k*(w-v*r-v*n) ∨ g*(v*r) = k*(w-v*r-1/5*n) := by
    rw [Rat.max_def] at eq
    split at eq
    · right; rw [eq];grind
    · left
      have h := congrArg (· * ((k+g)*r+k*n)) eq
      have cancel : g*(v*r)*r = k*(w-v*r-v*n)*r := by grind
      exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [cancel];exact Rat.le_refl) p) l
  rw [Rat.min_def]
  split
  · have := Rat.mul_le_mul_of_nonneg_right (show v ≤ 1/5 by assumption) kn
    grind
  · have := Rat.mul_le_mul_of_nonneg_right (show 1/5 ≤ v by grind) kn
    grind

theorem Middle.balance (h : Middle j z) (eq : v*R j = root j z) :
    G z*(v*R j) = K j z*room j z v := by
  obtain ⟨kp,_,_,_,dp,_,dq,_⟩ := h.bounds
  exact shift h.r.1 (Rat.mul_nonneg (Rat.le_of_lt kp) (N_nn j))
    (Rat.le_of_lt dp) (Rat.le_of_lt dq) h.equations.1 h.equations.2 eq

theorem Middle.square (h : Middle j z) (s : Rat) :
    1/100000000 < G z*root j z + K j z*(s-root j z) - (s-G z)*(j-s) := by
  have sq := h.margin
  have nn : 0 ≤ (s-c/2)*(s-c/2) := by
    by_cases p : 0 ≤ s-c/2
    · exact Rat.mul_nonneg p p
    have := Rat.mul_nonneg (show 0 ≤ c/2-s by grind) (show 0 ≤ c/2-s by grind)
    grind
  unfold K
  unfold D at sq
  grind

end KMST.Boost
