import KMST.Boost.Constants

namespace KMST.Boost
set_option autoImplicit false

/-! Convex combinations on a rectangle. A certificate uses a cubic in
the first coordinate and a quadratic in the second. -/

def blend (x u v : Rat) := (1-x)*u+x*v

def quad (x u v w : Rat) := blend x (blend x u v) (blend x v w)

def cubic (x u v w r : Rat) := blend x (quad x u v w) (quad x v w r)

def Unit (x : Rat) := 0 ≤ x ∧ x ≤ 1

variable {x u v w r b : Rat}

theorem blend_gt (ok : Unit x) (hu : b < u) (hv : b < v) : b < blend x u v := by
  obtain ⟨lo,hi⟩ := ok
  by_cases p : x = 0
  · rw [p];unfold blend;grind
  have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hu) (show 0 ≤ 1-x by grind)
  have := Rat.mul_lt_mul_of_pos_left hv (show 0 < x by grind)
  unfold blend
  grind

theorem quad_gt (ok : Unit x) (hu : b < u) (hv : b < v) (hw : b < w) :
    b < quad x u v w := blend_gt ok (blend_gt ok hu hv) (blend_gt ok hv hw)

theorem cubic_gt (ok : Unit x) (hu : b < u) (hv : b < v) (hw : b < w) (hr : b < r) :
    b < cubic x u v w r := blend_gt ok (quad_gt ok hu hv hw) (quad_gt ok hv hw hr)

theorem coordinate {l h j : Rat} (pos : l < h) (lo : l ≤ j) (hi : j ≤ h) :
    ∃ x, Unit x ∧ j = blend x l h := by
  let x := (j-l)/(h-l)
  have positive : 0 < h-l := by grind
  have eq : x*(h-l) = j-l := Rat.div_mul_cancel (by grind)
  have low : 0 ≤ x := Rat.le_of_mul_le_mul_right (by rw [eq];grind) positive
  have high : x ≤ 1 := Rat.le_of_mul_le_mul_right (by rw [eq];grind) positive
  exact ⟨x,⟨low,high⟩,by unfold blend;grind⟩

def P₁ (j z : Rat) :=
  D j z*((K j z+G z)*R j+K j z*raw j) - (j-c)*K j z*W z*R j

def P₂ (j z : Rat) :=
  D j z*(K j z+G z) - (j-c)*K j z*(W z-raw j/5)

end KMST.Boost
