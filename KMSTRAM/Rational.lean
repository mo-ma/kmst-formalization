import KMSTRAM.Fraction

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {a b : ι → Int} {f g : ι → Rat}

theorem Signed.lt (l : Signed src x a) (r : Signed src x b) :
    Fast src x (fun i => .atom (if a i < b i then 1 else 0)) := by
  refine ((l.pos.add r.negPart).lt (r.pos.add l.negPart)).congr ?_
  intro i
  split <;> split <;> first | rfl | omega

theorem Signed.sign (h : Signed src x a) : Signed src x (fun i => (a i).sign) := by
  have lo := h.negPart.run.width
  have hi := h.pos.run.width
  have zero := Fast.fixed src x (signed 0)
  have neg := Fast.fixed src x (signed (-1))
  have pos := Fast.fixed src x (signed 1)
  refine ⟨(lo.choose (hi.choose zero pos) neg).congr ?_,?_⟩
  · intro i
    simp only [width_eq_zero]
    split
    · split
      · rw [show a i = 0 by omega];rfl
      · rw [Int.sign_eq_one_of_pos (show 0 < a i by omega)]
    · rw [Int.sign_eq_neg_one_of_neg (show a i < 0 by omega)]
  · refine (Bound.const src (width 1)).smaller ?_
    intro i
    rw [Int.natAbs_sign]
    split <;> decide

namespace Fraction

theorem neg (u : Fraction src x f) : Fraction src x (fun i => -f i) :=
  of_parts u.num.neg u.den (fun _ => Rat.neg_num _) (fun _ => Rat.neg_den _)

theorem add (u : Fraction src x f) (v : Fraction src x g) :
    Fraction src x (fun i => f i+g i) := by
  have top := (u.num.mul (.nat v.den)).add (v.num.mul (.nat u.den))
  have bot := u.den.mul v.den
  refine (reduce top bot (fun i => Nat.mul_pos (f i).den_pos (g i).den_pos)).congr ?_
  intro i
  have eq := Rat.divInt_add_divInt (f i).num (g i).num
    (Int.natCast_ne_zero.mpr (f i).den_nz) (Int.natCast_ne_zero.mpr (g i).den_nz)
  rw [Rat.num_divInt_den,Rat.num_divInt_den] at eq
  rw [Int.natCast_mul,← eq]

theorem sub (u : Fraction src x f) (v : Fraction src x g) :
    Fraction src x (fun i => f i-g i) :=
  (u.add v.neg).congr (by intro i;grind)

theorem mul (u : Fraction src x f) (v : Fraction src x g) :
    Fraction src x (fun i => f i*g i) := by
  refine (reduce (u.num.mul v.num) (u.den.mul v.den)
    (fun i => Nat.mul_pos (f i).den_pos (g i).den_pos)).congr ?_
  intro i
  rw [Int.natCast_mul,← Rat.divInt_mul_divInt,Rat.num_divInt_den,Rat.num_divInt_den]

theorem inv (u : Fraction src x f) : Fraction src x (fun i => (f i)⁻¹) := by
  have mag := u.num.abs
  have den : Value src x (fun i => if (f i).num = 0 then 1 else (f i).num.natAbs) := by
    refine ⟨(mag.run.width.choose (Fast.fixed _ _ (wide 1)) mag.run).congr ?_,
      (mag.size.add (Bound.const _ (width 1))).mono ?_⟩
    · intro i
      simp only [width_eq_zero]
      split <;> split <;> first | rfl | omega
    intro i
    split <;> omega
  exact of_parts (u.num.sign.mul (.nat u.den)) den
    (fun i => Rat.num_inv _) (fun i => Rat.den_inv _)

theorem div (u : Fraction src x f) (v : Fraction src x g) :
    Fraction src x (fun i => f i/g i) :=
  (u.mul v.inv).congr (fun _ => (Rat.div_def _ _).symm)

theorem lt (u : Fraction src x f) (v : Fraction src x g) :
    Fast src x (fun i => .atom (if f i < g i then 1 else 0)) := by
  refine ((u.num.mul (.nat v.den)).lt (v.num.mul (.nat u.den))).congr ?_
  intro i
  simp only [Rat.lt_iff]

end Fraction
end KMST.RAM
