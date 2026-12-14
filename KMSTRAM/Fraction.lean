import KMSTRAM.Values
import KMST.Bit.Rational

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

theorem div_part {a : Int} {d : Nat} (h : (d : Int) ∣ a) (pos : 0 < d) :
    (a/(d:Int)).toNat = a.toNat/d := by
  have factor : ∀ b : Int, (b*(d:Int)).toNat = b.toNat*d := by
    intro b
    by_cases hb : 0 ≤ b
    · rw [Int.toNat_mul hb (by omega),Int.toNat_natCast]
    have bad := Int.mul_nonpos_of_nonpos_of_nonneg (show b ≤ 0 by omega)
      (show (0:Int) ≤ d by omega)
    rw [show (b*(d:Int)).toNat = 0 by omega,show b.toNat = 0 by omega,Nat.zero_mul]
  have eq := factor (a/(d:Int))
  rw [Int.ediv_mul_cancel h] at eq
  rw [eq,Nat.mul_div_cancel _ pos]

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {a : ι → Int} {d : ι → Nat} {f g : ι → Rat}

theorem Signed.div (u : Signed src x a) (v : Value src x d)
    (pos : ∀ i, 0 < d i) (dvd : ∀ i, (d i : Int) ∣ a i) :
    Signed src x (fun i => a i/(d i : Int)) := by
  refine of_parts (u.pos.div v pos) (u.negPart.div v pos) ?_
  intro i
  rw [← div_part (dvd i) (pos i),← div_part (Int.dvd_neg.mpr (dvd i)) (pos i),
    Int.neg_ediv_of_dvd (dvd i)]
  omega

def fraction (q : Rat) := Data.pair (signed q.num) (wide q.den)

structure Precision (src : ι → List Nat) (f : ι → Rat) : Prop where
  num : Bound src (fun i => width (f i).num.natAbs)
  den : Bound src (fun i => width (f i).den)

theorem small_width {n m : Nat} (le : m ≤ 2^n) : width m ≤ n+1 := by
  apply width_le
  rw [Nat.pow_succ]
  have := Nat.pow_pos (n := n) (by decide : 0 < 2)
  omega

theorem Precision.of_small (cap : Bound src d) (small : ∀ i, Bit.Small (d i) (f i)) :
    Precision src f :=
  ⟨(cap.add (Bound.const _ 1)).mono (fun i => small_width (small i).1),
    (cap.add (Bound.const _ 1)).mono (fun i => small_width (small i).2)⟩

theorem Precision.pull (a : Precision src f) (r : κ → ι) :
    Precision (fun i => src (r i)) (fun i => f (r i)) :=
  ⟨a.num.pull r,a.den.pull r⟩

structure Fraction (src : ι → List Nat) (x : ι → Data) (f : ι → Rat) : Prop where
  run : Fast src x (fun i => fraction (f i))
  size : Precision src f

namespace Fraction

theorem pull (h : Fraction src x f) (r : κ → ι) :
    Fraction (fun i => src (r i)) (fun i => x (r i)) (fun i => f (r i)) :=
  ⟨h.run.pull r,h.size.pull r⟩

theorem comp (h : Fraction src y f) (a : Fast src x y) : Fraction src x f :=
  ⟨a.comp h.run,h.size⟩

theorem congr (h : Fraction src x f) (eq : ∀ i, f i = g i) : Fraction src x g :=
  funext eq ▸ h

theorem const (src : ι → List Nat) (x : ι → Data) (a : Rat) :
    Fraction src x (fun _ => a) :=
  ⟨Fast.fixed _ _ _,Bound.const _ _,Bound.const _ _⟩

theorem num (h : Fraction src x f) : Signed src x (fun i => (f i).num) := by
  have r := h.run
  unfold fraction at r
  exact ⟨r.fst,h.size.num⟩

theorem den (h : Fraction src x f) : Value src x (fun i => (f i).den) := by
  have r := h.run
  unfold fraction at r
  exact ⟨r.snd,h.size.den⟩

theorem of_parts (u : Signed src x a) (v : Value src x d)
    (num : ∀ i, (f i).num = a i) (den : ∀ i, (f i).den = d i) : Fraction src x f := by
  have r : Signed src x (fun i => (f i).num) := (funext num).symm ▸ u
  have s := v.congr (fun i => (den i).symm)
  exact ⟨r.run.pair s.run,r.size,s.size⟩

theorem reduce (u : Signed src x a) (v : Value src x d) (pos : ∀ i, 0 < d i) :
    Fraction src x (fun i => Rat.divInt (a i) (d i)) := by
  have factor := u.abs.gcd v pos
  have p (i : ι) := Nat.gcd_pos_of_pos_right (a i).natAbs (pos i)
  have dvd (i : ι) : (((a i).natAbs.gcd (d i)) : Int) ∣ a i :=
    Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _))
  refine of_parts (u.div factor p dvd) (v.div factor p) ?_ ?_ <;>
    intro i <;> rw [Rat.divInt_ofNat,← Rat.normalize_eq_mkRat (Nat.ne_of_gt (pos i)),
      Rat.normalize_eq]

end Fraction
end KMST.RAM
