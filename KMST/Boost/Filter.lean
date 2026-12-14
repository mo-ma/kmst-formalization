import KMST.Boost.Prediction

namespace KMST.Boost
set_option autoImplicit false

variable {j z t u x y v s b : Rat}

def rate (u : Rat) := min u (1/5)
def tilt (u : Rat) := 1275/10000*rate u

/-- Inequalities obtained from the two transport estimates and
minimality of J against deletion of the vertices outside O. -/
structure Deletion (j k y w D D' u E : Rat) : Prop where
  subset : k ≤ j
  time : 0 ≤ u
  yi : 0 ≤ y
  yj : 0 ≤ w
  di : 0 ≤ D
  dj : 0 ≤ D'
  witness : ∃ δ F F' A : Rat,
    E = A-j-F ∧
    F ≤ A-j-92/100*D-u*y-δ ∧
    F' ≤ A-k-92/100*D'-u*w-δ ∧
    (u-tilt u)*w ≤ δ ∧ F+(1+tilt u)*(j-k)+(u-tilt u)*y-δ ≤ F'

variable {k w m n E : Rat}

theorem rates (up : 0 ≤ u) : 0 ≤ rate u ∧ rate u ≤ u ∧ rate u ≤ 1/5 := by
  rw [rate,Rat.min_def];split <;> grind

theorem Deletion.mean (h : Deletion j k y w m n u E) :
    92/100*(m/10+9*n/10) +
      rate u*(88525/100000*y+98725/100000*w+11475/100000*(j-k)) ≤ E := by
  obtain ⟨δ,F,F',A,eq,one,two,cut,drop⟩ := h.witness
  have le := (rates h.time).2.1
  have := Rat.mul_le_mul_of_nonneg_right le h.yi
  have := Rat.mul_le_mul_of_nonneg_right le h.yj
  unfold tilt at *
  grind

theorem Deletion.filter_bound (h : Deletion j k y w m n u E)
    (one : FailedHelper j y m) (two : FailedHelper k w n) :
    rate u*N j ≤ E := by
  obtain ⟨lo,_,hi⟩ := rates h.time
  have paid := h.mean
  have im := h.di
  have jn := h.dj
  have small := h.subset
  have left := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt one) lo
  have right := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt two) lo
  have gap := Rat.mul_le_mul_of_nonneg_left small lo
  have cap := Rat.mul_le_mul_of_nonneg_right hi im
  have cap' := Rat.mul_le_mul_of_nonneg_right hi jn
  have adj := raw_formula j
  unfold FailedHelper A₀ θ B₀ at left right
  unfold A₀ θ at adj
  have factor := congrArg (fun q => rate u*q) adj
  have nn : 0 ≤ E := by
    have := Rat.mul_le_mul_of_nonneg_left (show (0:Rat) ≤
       88525/100000*y+98725/100000*w+11475/100000*(j-k) by
        have := h.yi;have := h.yj;grind) lo
    grind
  rw [N,Rat.max_def]
  split
  · have := Rat.mul_nonneg lo (show 0 ≤ raw j by assumption)
    grind
  · rw [Rat.mul_zero];exact nn

end KMST.Boost
