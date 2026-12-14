import KMST.Bit.Rational

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Arithmetic on a single common denominator. The width parameter
measures the integer numerator, with one spare sign bit implicit. -/
namespace KMST.Bit
open Param

def On (D n : Nat) (x : Rat) := Word D (2^n) x

namespace On
variable {x y : Rat} {D E n m a b : Nat}

theorem zero (D n : Nat) : On D n 0 := Word.zero _ _

theorem self (s : Small n x) : On x.den n x := (Word.self x).mono s.1

theorem mono (w : On D n x) (le : n ≤ m) : On D m x :=
  Word.mono w (Nat.pow_le_pow_right (by decide) le)

theorem small (w : On D n x) (pos : 0 < D) (bound : D ≤ 2^n) : Small n x :=
  from_word w pos bound (Nat.le_refl _)

theorem widen (w : On D n x) (le : E ≤ 2^m) : On (D*E) (n+m) x := by
  unfold On;rw [Nat.pow_add]
  exact (Word.widen w E).mono (Nat.mul_le_mul_left _ le)

theorem plus (u : On D n x) (v : On D n y) : On D (n+1) (x+y) := by
  unfold On;rw [Nat.pow_succ,Nat.mul_two]
  exact Word.plus u v

theorem minus (u : On D n x) (v : On D n y) : On D (n+1) (x-y) := by
  unfold On;rw [Nat.pow_succ,Nat.mul_two]
  exact Word.minus u v

theorem mul (u : On D n x) (v : On E m y) : On (D*E) (n+m) (x*y) := by
  obtain ⟨k,hk,le⟩ := u
  obtain ⟨l,hl,lt⟩ := v
  refine ⟨k*l,?_,?_⟩
  · rw [Rat.natCast_mul,Rat.intCast_mul,← hk,← hl]
    grind
  · rw [Int.natAbs_mul,Nat.pow_add];exact Nat.mul_le_mul le lt

theorem times (u : On D n x) (le : a ≤ 2^m) : On D (n+m) ((a:Rat)*x) := by
  unfold On;rw [Rat.mul_comm,Nat.pow_add]
  exact (Word.times u a).mono (Nat.mul_le_mul_left _ le)

theorem divide (u : On D n x) (pos : 0 < a) : On (D*a) n (x/(a:Rat)) := by
  obtain ⟨k,eq,sm⟩ := u
  have nz := Rat.natCast_pos.mpr pos
  refine ⟨k,?_,sm⟩
  rw [Rat.natCast_mul,Rat.mul_comm (D:Rat),← Rat.mul_assoc,Rat.div_mul_cancel
    (show (a:Rat) ≠ 0 by grind),eq]

theorem sum_word {α : Type} {f : α → Rat} {xs : List α} (h : ∀ x ∈ xs, On D n (f x)) :
    Word D (2^n * xs.length) (total f xs) := by
  induction xs with
  | nil => exact Word.zero _ _
  | cons a xs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,total]
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    exact Word.plus head (ih tail)

theorem sum {α : Type} {f : α → Rat} {xs : List α} (h : ∀ x ∈ xs, On D n (f x))
    (le : xs.length ≤ 2^m) : On D (n+m) (total f xs) := by
  unfold On;rw [Nat.pow_add]
  exact (sum_word h).mono (Nat.mul_le_mul_left _ le)

end On
end KMST.Bit
