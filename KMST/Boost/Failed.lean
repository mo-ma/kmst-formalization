import KMST.Boost.Balance

namespace KMST.Boost
set_option autoImplicit false

variable {j z t u x y v s b : Rat}

def cut (j : Rat) (s : Rat) := s + min (s/R j) (1/5)*N j

structure Failed (j z t : Rat) : Prop extends Range j z where
  nonneg : 0 ≤ t
  loss : cut j (S j z t) < W z

structure Pair (j z t u : Rat) : Prop extends Failed j z t where
  stepSize : u-t ≤ tol
  ordered : t ≤ u
  upper : u ≤ top
  positive : 0 < u

theorem Failed.bounds (h : Failed j z t) :
    G z ≤ S j z t ∧ S j z t < W z := by
  have le : G z ≤ S j z t := by
    have := Rat.mul_nonneg h.nonneg (Rat.le_of_lt h.r.1)
    unfold S;grind
  have p : 0 < S j z t / R j :=
    (Rat.lt_div_iff h.r.1).mpr (by have := h.gw.1;grind)
  have q : 0 ≤ min (S j z t/R j) (1/5) := by rw [Rat.min_def];split <;> grind
  have := Rat.mul_nonneg q (N_nn j)
  have := h.loss
  unfold cut at *
  grind

theorem Pair.right (h : Pair j z t u) : u*R j < S j z t ∧ u*R j < root j z ∨
    u*R j < S j z t ∧ j ≤ 200/1000 := by
  have le := h.step h.stepSize
  unfold tol at le
  have gl := h.gw.1
  have sp : u*R j < S j z t := by unfold S;grind
  by_cases low : j ≤ 200/1000
  · exact .inr ⟨sp,low⟩
  have mid : Middle j z := ⟨h.toRange,by grind⟩
  have := mid.above
  have lt := h.bounds.2
  unfold S at lt
  exact .inl ⟨sp,by grind⟩

private theorem small_quad (z : Rat) :
    1/100000000 < W z*W z - 1/5*(W z-G z) := by
  let x := W z - 45/1000
  have sq : 0 ≤ x*x := by
    by_cases p : 0 ≤ x
    · exact Rat.mul_nonneg p p
    have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind
  unfold x W d at sq
  unfold W G g d κ₀
  grind

theorem Failed.low (h : Failed j z t) (small : j ≤ 200/1000) :
    1/100000000 < S j z t*S j z t-j*(S j z t-G z) := by
  obtain ⟨l,r⟩ := h.bounds
  have : S j z t+W z < 1/5 := by have := h.gw;grind
  have := Rat.mul_nonneg (show 0 ≤ W z-S j z t by grind)
    (show 0 ≤ 1/5-S j z t-W z by grind)
  have := Rat.mul_le_mul_of_nonneg_right small (show 0 ≤ S j z t-G z by grind)
  have := small_quad z
  grind

theorem Middle.stop (h : Middle j z) (good : G z < W z) (clipped : s ≤ root j z) :
    1/100000000 < s*s-j*(s-G z) := by
  let v := root j z/R j
  have e : v*R j = root j z := Rat.div_mul_cancel (by have := h.r.1;grind)
  have p : 0 < root j z := by
    have b := h.above
    have := h.gw.1
    grind
  have vp : 0 < v := (Rat.lt_div_iff h.r.1).mpr (by rw [Rat.zero_mul];exact p)
  have pv : 0 ≤ min v (1/5) := by rw [Rat.min_def];split <;> grind
  have pay := Rat.mul_nonneg pv (N_nn j)
  have plus := Rat.mul_pos h.bounds.2.1 (Rat.mul_pos vp h.r.1)
  have eq := h.balance e
  have fit : 0 < room j z v := Rat.lt_of_mul_lt_mul_left
    (by rw [Rat.mul_zero,← eq];exact plus) (Rat.le_of_lt h.bounds.1)
  unfold room at fit
  have := h.lo
  have := h.gw
  have := Rat.mul_nonneg (show 0 ≤ root j z-s by grind)
    (show 0 ≤ j-s-root j z by grind)
  have := h.square (root j z)
  grind

theorem no_top (h : Failed j z top) : False := by
  obtain ⟨gl,_,_,_,_,limit⟩ := h.gw
  obtain ⟨rp,rh⟩ := h.r
  have price := h.bounds.2
  have big : 16/100 < S j z top / R j := by
    apply (Rat.lt_div_iff rp).mpr
    unfold S top at *
    unfold Δ d κ₀ at limit
    grind
  have lt : 16/100 ≤ min (S j z top / R j) (1/5) := by rw [Rat.min_def];split <;> grind
  have a1 := Rat.mul_le_mul_of_nonneg_right lt (N_nn j)
  have a2 := h.loss
  have a3 := raw_formula j
  have a4 := raw_le j
  have a5 : 0 ≤ R j := Rat.le_of_lt rp
  unfold cut at a2
  have due : top * R j + 16/100 * raw j < Δ := by
    unfold S at *
    grind
  unfold R a d at a5
  unfold A₀ θ e₀ d at a3
  unfold top R a Δ d κ₀ at due
  grind

end KMST.Boost
