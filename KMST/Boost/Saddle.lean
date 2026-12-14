import KMST.Boost.Choice

namespace KMST.Boost
set_option autoImplicit false

variable {j z t u x y v s b : Rat}

/-- Scalar sufficient conditions for the two purchase switch. H and L
are gains at the exchange price. b is the half-bill of the first tree. -/
structure Saddle (x H L b : Rat) : Prop where
  pos : 0 < x
  small : x ≤ H
  large : x < L
  cross : x*b ≤ H*(L-x)

private theorem slope {r a₁ H : Rat} (slack : 0 ≤ a₁) (gap : a₁ < r)
    (first : x+a₁ ≤ H) (second : x+a₁+(x-r) ≤ H) :
    x*(1+a₁/r) ≤ H := by
  have rp : 0 < r := by grind
  have eq : a₁/r*r = a₁ := Rat.div_mul_cancel (by grind)
  have val : 0 ≤ a₁/r := Rat.le_of_mul_le_mul_right (by rw [eq];grind) rp
  have low : a₁/r ≤ 1 := Rat.le_of_mul_le_mul_right (by rw [eq];grind) rp
  by_cases le : x ≤ r
  · have := Rat.mul_le_mul_of_nonneg_left le val
    grind
  · have := Rat.mul_le_mul_of_nonneg_left low (show 0 ≤ x-r by grind)
    grind

theorem Chosen.exchange {H L : Rat} (h : Chosen j z t u v) (p : Pair j z t u)
    (pos : 0 < x) (bill : b ≤ j-S j z t)
    (first : x+S j z t-v*R j ≤ H)
    (second : 2*x+S j z t-W z+min v (1/5)*N j ≤ H)
    (large : G z*v ≤ u*(L-x)) : Saddle x H L b := by
  have hp := h.positive
  have vp : 0 < v := by have := p.positive;have := h.lower;grind
  have gp : 0 < G z := by have := p.gw.1;grind
  have gain := Rat.mul_pos gp vp
  have lp : x < L := Rat.lt_of_mul_lt_mul_left (by grind) (Rat.le_of_lt p.positive)
  have last := h.cap
  have hs : x ≤ H := by grind
  refine ⟨pos,hs,lp,?_⟩
  have diff : 0 ≤ S j z t-v*R j := by grind
  have bound := slope (x := x) diff h.slack (by grind : x+(S j z t-v*R j) ≤ H)
    (by unfold room;grind)
  have main := Rat.mul_le_mul_of_nonneg_left h.price (Rat.le_of_lt pos)
  have left := Rat.mul_le_mul_of_nonneg_left bill
    (Rat.le_of_lt (Rat.mul_pos pos (Rat.mul_pos p.positive p.r.1)))
  have right := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt (Rat.mul_pos gain p.r.1))
  have high := Rat.mul_le_mul_of_nonneg_right large
    (Rat.le_of_lt (Rat.mul_pos p.r.1 (show 0 < H by grind)))
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos p.positive p.r.1)
  grind

theorem large_gain {Y gain L : Rat} (p : Pair j z t u) (h : Chosen j z t u v)
    (bad : gain < 0) (premium : G z-u*Y ≤ gain) (scale : x+gain+v*Y ≤ L) :
    G z*v ≤ u*(L-x) := by
  have high := Rat.mul_le_mul_of_nonneg_left scale (Rat.le_of_lt p.positive)
  have low := Rat.mul_le_mul_of_nonneg_left premium (Rat.le_of_lt p.positive)
  have := Rat.mul_le_mul_of_nonneg_left (show G z ≤ u*Y by grind)
    (show 0 ≤ v-u by have := h.lower;grind)
  grind

end KMST.Boost
