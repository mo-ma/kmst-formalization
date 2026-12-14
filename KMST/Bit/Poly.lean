import KMST.Driver

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Polynomial bounds use exactly the envelope in the machine goal. -/
namespace KMST.Bit
open Driver

def Poly (f : Nat → Nat) := ∃ K e, ∀ n, f n ≤ envelope K e n

namespace Poly
variable {f g : Nat → Nat}

theorem fixed (k : Nat) : Poly (fun _ => k) :=
  ⟨k,0,fun n => by simp [envelope]⟩

theorem input : Poly (fun n => n) :=
  ⟨1,1,fun n => by simp [envelope]⟩

theorem mono (a : Poly f) (h : ∀ n, g n ≤ f n) : Poly g := by
  obtain ⟨k,e,hk⟩ := a
  exact ⟨k,e,fun n => Nat.le_trans (h n) (hk n)⟩

theorem mul (a : Poly f) (b : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨k,e,hk⟩ := a
  obtain ⟨l,d,hl⟩ := b
  refine ⟨k*l,e+d,fun n => Nat.le_trans (Nat.mul_le_mul (hk n) (hl n)) ?_⟩
  unfold envelope
  rw [Nat.pow_add,Nat.mul_mul_mul_comm]
  exact Nat.le_refl _

theorem add (a : Poly f) (b : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨k,e,hk⟩ := a
  obtain ⟨l,d,hl⟩ := b
  refine ⟨k+l,e+d,fun n => Nat.le_trans (Nat.add_le_add (hk n) (hl n)) ?_⟩
  unfold envelope
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem pow (a : Poly f) (k : Nat) : Poly (fun n => f n ^ k) := by
  induction k with
  | zero => simp only [Nat.pow_zero];exact fixed _
  | succ k ih => simp only [Nat.pow_succ];exact ih.mul a

theorem comp (a : Poly f) (b : Poly g) : Poly (fun n => f (g n)) := by
  obtain ⟨k,e,hk⟩ := a
  exact ((fixed k).mul ((b.add (fixed 1)).pow e)).mono (fun n => hk _)

theorem sub (a : Poly f) (g : Nat → Nat) : Poly (fun n => f n - g n) :=
  a.mono (fun _ => Nat.sub_le _ _)

end Poly
end KMST.Bit
