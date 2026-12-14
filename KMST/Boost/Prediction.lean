import KMST.Boost.Bounds

namespace KMST.Boost
set_option autoImplicit false

variable {j z t u x y v s b : Rat}

/-- Scalar part of the prediction lemma. B₁ and B₂ are the charges on
one-boundary and multi-boundary groups. B is the removable part. -/
structure Prediction (p y C₁ C₂ x₁ : Rat) : Prop where
  estimate : C₁+x₁/2 + 3/2*C₂ ≤ (1+3/2*(σ/2))*(p+3*y)

theorem prediction {p y C₁ C₂ x₁ x₂ B₁ B₂ B yD : Rat}
    (first : C₁+x₁/2 ≤ p-B₂+3/2*y)
    (second : C₂ ≤ σ/2*(p-B+3*y)+x₂)
    (omits : x₂ ≤ yD+(B₁+B₂)/(3/2))
    (kept : B₁-B ≤ 3/2*(y-yD)) (removed : 0 ≤ B) :
    Prediction p y C₁ C₂ x₁ := by
  constructor
  unfold σ at *
  grind

/-- The benefit of the two purchased trees in terms of the prediction
lemma, measured after paying the links. -/
def Benefit (j y D ν x gain₁ gain₂ : Rat) :=
  (gain₁-x/2+3/2*gain₂)/(5/2) ≥ A₀*j-2*θ*ν-θ*D-2*θ*y-e₀

theorem Prediction.benefit {C₁ C₂ ν D gain₁ gain₂ : Rat}
    (h : Prediction (j+2*ν+D-y) y C₁ C₂ x)
    (g₁ : j-C₁-e₀ ≤ gain₁) (g₂ : j-C₂-e₀ ≤ gain₂) :
    Benefit j y D ν x gain₁ gain₂ := by
  have := h.estimate
  unfold Benefit A₀ θ
  unfold σ at this
  grind

/-- Information about the first helper tree if its price search fails. -/
structure Miss (j y z x gain : Rat) : Prop where
  outside : ∃ j₁ y₁ u : Rat, 0 ≤ u ∧ 0 ≤ y₁ ∧ y-x ≤ y₁ ∧
    j-y-x ≤ j₁-y₁ ∧ gain < u*(a-j₁) ∧ gain+u*y₁ < W z

theorem Miss.loss {gain : Rat} (failure : Miss j y z x gain)
    (r : Range j z) (xp : 0 ≤ x) (yl : 0 ≤ y)
    (ys : y < 69/1000) (high : 37/100 < j-y) :
    gain-x/2 < W z - 112/1000*y + 24/100*z := by
  obtain ⟨j₁,y₁,u,up,yp,collect,coverage,price,gap⟩ := failure.outside
  obtain ⟨_,_,wl,wh,_⟩ := r.gw
  have zp := r.zlo
  by_cases pos : 0 < gain
  · have jp : 0 < a-j₁ := Rat.lt_of_mul_lt_mul_left (by grind) up
    have l := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt price) yp
    have k := Rat.mul_lt_mul_of_pos_right gap jp
    have bound : a-j₁+y₁ ≤ 60/100+x := by unfold a d;grind
    have gn : gain < W z := by have := Rat.mul_nonneg up yp;grind
    have scaled := Rat.mul_le_mul_of_nonneg_left bound (show 0 ≤ W z-gain by grind)
    have left := Rat.mul_le_mul_of_nonneg_left collect (show 0 ≤ W z by grind)
    have right := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt wh) xp
    have extra := Rat.mul_nonneg (Rat.le_of_lt pos) xp
    have total : W z*y < (W z-gain)*(60/100)+138/1000*x := by grind
    have yz := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt ys) zp
    unfold W d at total ⊢
    grind
  · grind

def FailedHelper (j y D : Rat) := A₀*j-2*d-e₀ < B₀*y+θ*D

theorem failed_helper {ν D gain₁ gain₂ : Rat} (r : Range j z)
    (eq : z = 965/1000*ν) (xp : 0 ≤ x) (yp : 0 ≤ y) (dp : 0 ≤ D)
    (benefit : Benefit j y D ν x gain₁ gain₂)
    (one : Miss j y z x gain₁) (two : gain₂ < W z) :
    FailedHelper j y D := by
  apply Classical.byContradiction
  intro no
  have hi := r.jhi
  unfold a d at hi
  unfold FailedHelper A₀ θ d e₀ B₀ at no
  have ys : y < 69/1000 := by grind
  have high : 37/100 < j-y := by grind
  have record := one.loss r xp yp ys high
  have := r.zlo
  unfold Benefit A₀ θ e₀ at benefit
  unfold W d at record two
  grind

end KMST.Boost
