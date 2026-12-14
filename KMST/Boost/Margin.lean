import KMST.Boost.Roots

namespace KMST.Boost
set_option autoImplicit false

variable {j z t u x y v s b : Rat}

private theorem clear {d k r p : Rat}
    (ok : 0 < r) (cap : r ≤ 3) (eq : y*r = p)
    (gap : e₀ < d*r-k*p) : 1/100000000 < d-k*y := by
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt ok)
  rw [show (d-k*y)*r = d*r-k*(y*r) by grind,eq]
  unfold e₀ at gap
  grind

namespace Middle

theorem first_margin (h : Middle j z) :
    1/100000000 < D j z-(j-c)*y₁ j z := by
  obtain ⟨_,_,_,dp,p,pc,_,_⟩ := h.bounds
  obtain ⟨kl,_,_,hi⟩ := h.k h.lo
  have cert : e₀ < P₁ j z := by
    by_cases l : j ≤ 370/1000
    · exact box1a h.lo l h.zlo (Rat.le_of_lt h.zhi)
    by_cases m : j ≤ 510/1000
    · exact box1b (by grind) m h.zlo (Rat.le_of_lt h.zhi)
    exact box1c (by grind) (Rat.le_of_lt hi) h.zlo (Rat.le_of_lt h.zhi)
  apply clear p pc h.equations.1
  have kpos : 0 ≤ K j z := by grind
  have grow := Rat.mul_le_mul_of_nonneg_left (raw_le j) kpos
  have := Rat.mul_le_mul_of_nonneg_left grow (Rat.le_of_lt dp)
  unfold P₁ at cert
  unfold den₁
  grind

theorem second_margin (h : Middle j z) :
    1/100000000 < D j z-(j-c)*y₂ j z := by
  by_cases l : j ≤ 370/1000
  · rw [h.same l];exact h.first_margin
  obtain ⟨_,_,_,_,_,_,q,qc⟩ := h.bounds
  obtain ⟨kl,_,jc,hi⟩ := h.k h.lo
  have cert : e₀ < P₂ j z := by
    by_cases m : j ≤ 510/1000
    · exact box2b (by grind) m h.zlo (Rat.le_of_lt h.zhi)
    exact box2c (by grind) (Rat.le_of_lt hi) h.zlo (Rat.le_of_lt h.zhi)
  apply clear q qc h.equations.2
  have kpos : 0 < K j z := by grind
  have := Rat.mul_le_mul_of_nonneg_left (raw_le j) (Rat.le_of_lt (Rat.mul_pos jc kpos))
  unfold P₂ at cert
  unfold den₂
  grind

theorem margin (h : Middle j z) :
    1/100000000 < D j z-(j-c)*root j z := by
  rw [root,Rat.max_def]
  split
  · exact h.second_margin
  · exact h.first_margin

theorem above (h : Middle j z) : W z - 99/100 * G z < root j z := by
  obtain ⟨gp,gh,_,wh,_⟩ := h.gw
  obtain ⟨kl,_,_,_⟩ := h.k h.lo
  have low : y₂ j z ≤ root j z := by rw [root,Rat.max_def];split <;> grind
  suffices lt : W z - 99/100 * G z < y₂ j z by grind
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt h.bounds.2.2.2.2.2.2.1)
  rw [h.equations.2]
  have pos : 0 < G z := by grind
  unfold den₂
  by_cases m : j ≤ 370/1000
  · rw [N_zero m]
    have := Rat.mul_lt_mul_of_pos_right
      (show W z < 99/100*(K j z+G z) by grind) pos
    grind
  have kn : 275/1000 ≤ K j z := by unfold K c;grind
  have less : N j ≤ 41/10 * G z := by have := h.nhi;grind
  have := Rat.mul_le_mul_of_nonneg_left less (show 0 ≤ K j z by grind)
  have := Rat.mul_lt_mul_of_pos_right
    (show W z < 17/100*K j z+99/100*G z by grind) pos
  grind

end Middle
end KMST.Boost
