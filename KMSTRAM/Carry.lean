import KMSTRAM.Digits

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

def cut (n : Nat) : Nat → Nat
  | 0 => n
  | j+1 => cut n j / 2

theorem cut_le (n j : Nat) : cut n j ≤ n := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans (Nat.div_le_self _ _) ih

theorem cut_eq (n j : Nat) : cut n j = n / 2^j := by
  induction j with
  | zero => simp [cut]
  | succ j ih => rw [cut,ih,Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem cut_zero {n j : Nat} (h : width n ≤ j) : cut n j = 0 := by
  rw [cut_eq]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (width_lt n) (Nat.pow_le_pow_right (by decide) h))

namespace Carry

def value (sub : Bool) (a b c : Nat) :=
  if sub then 2 + a - (b+c) else a + (b+c)

def next (sub : Bool) (z : Nat) :=
  if sub then 1 - z/2 else z/2

def Rel (sub : Bool) (a b z c : Nat) : Prop :=
  if sub then a = z+b+c else z = a+b+c

def carry (sub : Bool) (a b : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => next sub (value sub (cut a j % 2) (cut b j % 2) (carry sub a b j))

def column (sub : Bool) (a b j : Nat) :=
  value sub (cut a j % 2) (cut b j % 2) (carry sub a b j)

variable {sub : Bool} {a b c z : Nat}

theorem digit (h : Rel sub a b z c) (bit : c < 2) :
    let d := value sub (a%2) (b%2) c
    d < 4 ∧ next sub d < 2 ∧ z = 2*(z/2)+d%2 ∧ Rel sub (a/2) (b/2) (z/2) (next sub d) := by
  cases sub <;> simp [Rel,value,next] at * <;> omega

theorem invariant (h : Rel sub a b z 0) (j : Nat) :
    Rel sub (cut a j) (cut b j) (cut z j) (carry sub a b j) ∧ carry sub a b j < 2 := by
  induction j with
  | zero => exact ⟨h,by rw [carry];decide⟩
  | succ j ih =>
    obtain ⟨_,lt,_,r⟩ := digit ih.1 ih.2
    exact ⟨r,lt⟩

theorem advance (h : Rel sub a b z 0) (j : Nat) :
    cut z j = 2*cut z (j+1) + column sub a b j % 2 :=
  (digit (invariant h j).1 (invariant h j).2).2.2.1

theorem endCol (h : Rel sub a b z 0) : cut z (width a + width b + 1) = 0 := by
  apply cut_zero
  have low : z ≤ a + b := by cases sub <;> simp [Rel] at h <;> omega
  exact Nat.le_trans (width_mono low) (width_add a b)

def state (sub : Bool) (a b j : Nat) := Data.pair (wide (cut a j))
  (.pair (wide (cut b j)) (.atom (carry sub a b j)))

end Carry
end KMST.RAM
