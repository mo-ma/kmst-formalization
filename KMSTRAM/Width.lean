import KMST.Bit.Poly
import WordRAM.Model

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Polynomial numerical bounds in binary input length fit with a
constant word-size multiplier. The only library-specific arithmetic
fact needed is an upper power-of-two bound for the base logarithm. -/
namespace KMST.RAM
open Driver WordRAM
set_option autoImplicit false

def span (xs : List Nat) := xs.length + xs.foldr max 0 + 2
def FitsBase (w : Nat) (xs : List Nat) := span xs < 2^w

theorem member {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

theorem bits_le (xs : List Nat) (m : Nat) (h : ∀ x ∈ xs, x ≤ m) :
    bits xs ≤ xs.length * (m+1) := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have := Nat.le_trans (Nat.log2_le_self x) head
    have := ih tail
    rw [bits,List.length_cons,Nat.succ_mul];omega

theorem FitsBase.size {xs : List Nat} {w : Nat} (h : FitsBase w xs) :
    bits xs + 1 ≤ (2^w)^2 := by
  have le := bits_le xs (xs.foldr max 0) (fun _ hx => member hx)
  unfold FitsBase span at h
  have mul := Nat.mul_le_mul (show xs.length+1 ≤ 2^w by omega)
    (show xs.foldr max 0 + 1 ≤ 2^w by omega)
  rw [Nat.succ_mul] at mul
  rw [Nat.pow_two]
  omega

theorem FitsBase.envelope {xs : List Nat} {w : Nat} (h : FitsBase w xs) (k e : Nat) :
    Driver.envelope k e (bits xs) < 2^((k+2*e)*w) := by
  have two : 2 ≤ 2^w := by unfold FitsBase span at h;omega
  have factor : k < (2^w)^k :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left two _)
  rw [Nat.mul_comm _ w,Nat.pow_mul,Nat.pow_add,Nat.pow_mul]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.size _))
    (Nat.mul_lt_mul_of_pos_right factor (Nat.pow_pos (Nat.pow_pos (by omega))))

theorem address_width {f : Nat → Nat} (poly : Bit.Poly f) :
    ∃ c, 0 < c ∧ ∀ xs w, FitsBase w xs → f (bits xs) < 2^(c*w) := by
  obtain ⟨k,e,le⟩ := poly
  refine ⟨k+2*e+1,Nat.succ_pos _,?_⟩
  intro xs w h
  exact Nat.lt_of_le_of_lt (le _) (Nat.lt_of_lt_of_le (h.envelope k e)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))))

end KMST.RAM
