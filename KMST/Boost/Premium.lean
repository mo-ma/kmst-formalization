import KMST.Boost.Filter
import KMST.Boost.Choice

namespace KMST.Boost
set_option autoImplicit false

variable {j z t u x y v s b : Rat}

def weight (ν : Rat) := 965/1000*ν
def baseGain (ν t j : Rat) := g - (1+t)*ν + t*R j

/-- The prize bound and all link costs, after division by the same
positive normalizer. -/
theorem premium {ν cost b value opt C : Rat} (pos : 0 ≤ t)
    (upper : C ≤ 1) (wo : a ≤ opt) (collected : value ≤ j+ν)
    (prize : cost/2 ≤ (1+t)*(value-opt)/(1+η)+(1-numerical.spec.kappa)*C)
    (links : b ≤ (1+η)*cost/2 + η*η/2) :
    baseGain ν t j ≤ j-b := by
  have p : 0 < 1+η := by decide +kernel
  have h := Rat.mul_le_mul_of_nonneg_right prize (Rat.le_of_lt p)
  rw [Rat.add_mul,Rat.div_mul_cancel (by grind)] at h
  have hd := Rat.mul_le_mul_of_nonneg_left upper
    (by decide +kernel : 0 ≤ (1+η)*(1-numerical.spec.kappa))
  have loss : (1-numerical.spec.kappa)*C*(1+η) + η*η/2 ≤ 1-κ₀ := by
    rw [Rat.mul_comm _ (1+η),← Rat.mul_assoc]
    rw [Rat.mul_one] at hd
    have add : ∀ {p q r : Rat}, p ≤ q → p+r ≤ q+r := by intros;grind
    exact Rat.le_trans (add hd) (Rat.le_of_lt purchase_slack)
  have := Rat.mul_le_mul_of_nonneg_left (show value-opt ≤ j+ν-a by grind)
    (show 0 ≤ 1+t by grind)
  unfold baseGain R g a
  unfold a at *
  grind

/-- A violation returned by a single-tree search. The increment u is
relative to μ. Each candidate is charged its full link-inclusive half-bill. -/
structure Violation (j b z u : Rat) : Prop where
  nonneg : 0 ≤ u
  witness : ∃ X F : Rat, 0 ≤ X ∧ a < F+b ∧
    F ≤ (1+u)*(a-j) ∧ F ≤ a+W z-X-j

theorem Violation.gap (h : Violation j b z u) : j-b < W z ∧ j-b < u*R j := by
  obtain ⟨X,F,_,_,_,_⟩ := h.witness
  unfold R
  grind

theorem Violation.bad (h : Violation j b z u) (large : a ≤ j) : j-b < 0 := by
  have := Rat.mul_le_mul_of_nonneg_left large h.nonneg
  have lt := h.gap.2
  unfold R at lt
  grind

variable {ν : Rat}

theorem first_small (gain : baseGain ν 0 j ≤ j-b)
    (h : Violation j b (weight ν) u) : weight ν < 18/1000 ∧ j < a := by
  have saving := h.gap.1
  unfold baseGain g κ₀ d at gain
  unfold W d weight at saving
  have zp : weight ν < 18/1000 := by unfold weight;grind
  refine ⟨zp,?_⟩
  by_cases hi : a ≤ j
  · have := h.bad hi;grind
  · grind

theorem benefit_floor (nn : 0 ≤ ν) (high : t ≤ top) :
    S j (weight ν) t ≤ baseGain ν t j := by
  unfold top at high
  have := Rat.mul_le_mul_of_nonneg_right high nn
  unfold S G weight baseGain
  grind

theorem after_filter (r : Range j z) (tp : 0 ≤ t)
    (price : S j z t ≤ j-b) {X F : Rat} (above : 0 ≤ X) (bad : a < F+b)
    (scaling : F ≤ (1+u)*(a-j))
    (filter : F ≤ a+W z-X-j-rate u*N j) : Failed j z t := by
  have le : S j z t/R j < u := by
    apply (Rat.div_lt_iff r.r.1).mpr
    unfold R
    grind
  have tr : min (S j z t/R j) (1/5) ≤ rate u := by
    rw [rate,Rat.min_def,Rat.min_def];split <;> split <;> grind
  have := Rat.mul_le_mul_of_nonneg_right tr (N_nn j)
  exact ⟨r,tp,by unfold cut;grind⟩

end KMST.Boost
