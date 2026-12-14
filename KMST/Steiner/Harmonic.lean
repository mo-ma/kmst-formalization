import KMST.Boost.Constants

namespace KMST.Steiner
set_option autoImplicit false

/-- Each of the links using a unit of the network pays an equal fraction. -/
def share (n : Nat) : Rat := 1 / (n : Rat)

def harm : Nat → Rat
  | 0 => 0
  | n+1 => harm n + share (n+1)

variable {n m : Nat}

theorem cast_pos (h : 0 < n) : 0 < (n : Rat) := by
  simpa using (Rat.natCast_lt_natCast (a := 0) (b := n)).mpr h

theorem charge (h : 0 < n) : share n * n = 1 :=
  Rat.div_mul_cancel (Rat.ne_of_gt (cast_pos h))

theorem share_nn (n : Nat) : 0 ≤ share n := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    apply Rat.le_of_mul_le_mul_right _ (cast_pos (Nat.succ_pos n))
    rw [charge (Nat.succ_pos n), Rat.zero_mul]
    decide +kernel

theorem discount (p : 0 < m) (l : m ≤ n) : share n ≤ share m := by
  apply Rat.le_of_mul_le_mul_right _ (cast_pos (Nat.lt_of_lt_of_le p l))
  rw [charge (Nat.lt_of_lt_of_le p l)]
  exact Rat.le_trans (show 1 ≤ share m * m by rw [charge p];exact Rat.le_refl)
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr l) (share_nn m))

theorem harm_nn (n : Nat) : 0 ≤ harm n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => rw [harm];have := share_nn (n+1);grind

theorem savings (le : m ≤ n) :
    harm m + (↑n - ↑m) * share n ≤ harm n := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero le;grind
  | succ n ih =>
    by_cases eq : m = n+1
    · rw [eq,Rat.sub_self,Rat.zero_mul,Rat.add_zero];exact Rat.le_refl
    have smaller : m ≤ n := by omega
    have saving : harm m + (↑n - ↑m) * share (n+1) ≤ harm n := by
      by_cases pos : 0 < n
      · have h := Rat.mul_le_mul_of_nonneg_left (discount pos (Nat.le_succ n))
          (show (0 : Rat) ≤ ↑n - ↑m by have := Rat.natCast_le_natCast.mpr smaller;grind)
        exact Rat.le_trans (Rat.add_le_add_left.mpr h) (ih smaller)
      · have h : n = m := by omega
        rw [h,Rat.sub_self,Rat.zero_mul,Rat.add_zero];exact Rat.le_refl
    conv => rhs; rw [harm]
    grind

/-- Upper bound on the expected further harmonic charge for an exposed unit.
After twelve promotions a geometric tail suffices. -/
def series : Nat → Nat → Rat
  | 0, n => 2 * share (n+1)
  | r+1, n => share (n+1) + series r (n+1) / 2

def future (n : Nat) := series (12-n) n

theorem series_nn (r n : Nat) : 0 ≤ series r n := by
  induction r generalizing n with
  | zero => rw [series];have := share_nn (n+1);grind
  | succ r ih => rw [series];have := share_nn (n+1);have := ih (n+1);grind

theorem future_nn (n : Nat) : 0 ≤ future n := series_nn _ _

theorem future_step (n : Nat) :
    share (n+1) + future (n+1) / 2 ≤ future n := by
  unfold future
  by_cases h : n < 12
  · rw [show 12-n = (12-(n+1))+1 by omega,series];exact Rat.le_refl
  · rw [show 12-n = 0 by omega,show 12-(n+1) = 0 by omega,series,series]
    have := discount (Nat.succ_pos n) (Nat.le_succ (n+1))
    grind

theorem future_zero : future 0 ≤ 138631/100000 := by decide +kernel

theorem series_decreases (r n : Nat) : series r (n+1) ≤ series r n := by
  have := discount (Nat.succ_pos n) (Nat.le_succ (n+1))
  induction r generalizing n with
  | zero => rw [series,series];grind
  | succ r ih =>
    rw [series,series]
    have bound := ih (n+1) (discount (Nat.succ_pos (n+1)) (Nat.le_succ (n+2)))
    grind

theorem series_cap (r n : Nat) : series r n ≤ 2 * share (n+1) := by
  induction r generalizing n with
  | zero => exact Rat.le_refl
  | succ r ih =>
    rw [series]
    have := discount (Nat.succ_pos n) (Nat.le_succ (n+1))
    have := ih (n+1)
    grind

theorem future_discount (le : m ≤ n) : future n ≤ future m := by
  induction le with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    refine Rat.le_trans ?_ ih
    have h := future_step n
    have k : future (n+1) ≤ 2 * share (n+1) := Rat.le_trans (series_decreases _ _) (series_cap _ _)
    grind

theorem harm_split (m n : Nat) : harm (m+n) ≤ harm m + harm n := by
  induction n with
  | zero => simp [harm,Rat.add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc,harm]
    conv => rhs;rhs;rw [harm]
    have := discount (Nat.succ_pos n) (show n+1 ≤ m+n+1 by omega)
    grind

/-- Extra reserve for duplicating a path at the next block boundary. -/
def extra : Nat → Rat
  | 0 => 1
  | d+1 => extra d / 2

theorem extra_bounds (d : Nat) : 0 < extra d ∧ extra d ≤ 1 := by
  induction d with
  | zero => decide +kernel
  | succ d ih => rw [extra];grind

theorem restart (d : Nat) : future 0 + extra (d+1) ≤ 2 := by
  rw [extra]
  have := (extra_bounds d).2
  have := future_zero
  grind

end KMST.Steiner
