import KMSTRAM.Rational

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

def places (f : Rat) := width f.num.natAbs + width f.den

theorem fits_places (f : Rat) : Bit.Small (places f) f := by
  unfold places
  constructor
  · exact Nat.le_trans (Nat.le_of_lt (width_lt _))
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  exact Nat.le_trans (Nat.le_of_lt (width_lt _))
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {f : ι → Rat} {n : ι → Nat}

theorem Precision.pow (p : Precision src f) (cap : Bound src n) :
    Precision src (fun i => (f i)^(n i)) := by
  have sz : Bound src (fun i => places (f i)) := p.num.add p.den
  exact Precision.of_small (sz.mul cap) (fun i => (fits_places (f i)).pow _)

theorem Fraction.pow (h : Fraction src x f)
    (exp : Fast src x (fun i => .atom (n i))) (cap : Bound src n) :
    Fraction src x (fun i => (f i)^(n i)) := by
  refine ⟨exp.iterate cap fraction (fun i j => (f i)^j)
    ((Fast.fixed _ _ (fraction 1)).congr (by simp)) ?_,h.size.pow cap⟩
  let ix (j : Steps n) := j.1
  let env (j : Steps n) := Data.pair (x j.1) (fraction ((f j.1)^j.2.val))
  have arg := Fast.id (fun j : Steps n => src j.1) env
  have base := (h.pull ix).comp arg.fst
  have sz : Bound (fun j : Steps n => src j.1) (fun j => j.2.val) :=
    (cap.pull ix).mono (fun j => Nat.le_of_lt j.2.isLt)
  have prev : Fraction (fun j : Steps n => src j.1) env (fun j => (f j.1)^j.2.val) :=
    ⟨arg.snd,(h.size.pull ix).pow sz⟩
  exact (prev.mul base).run.congr (by intro j;simp [ix,Rat.pow_succ])

end KMST.RAM
