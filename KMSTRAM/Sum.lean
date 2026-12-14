import KMSTRAM.Foot
import KMSTRAM.Prepare

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

variable {ι α : Type} {src : ι → List Nat} {x : ι → Data} {l : ι → List Rat}
  {xs : ι → List α} {e : α → Data}

theorem Fast.uniform (h : Fast src x (fun i => row fraction (l i))) (s : Space src x) :
    ∃ d, Bound src d ∧ ∀ i, ∀ r ∈ l i, Bit.Small (d i) r := by
  have arg := Fast.id (fun j : Slots l => src j.1)
    (fun j => .pair (x j.1) (fraction (item l j)))
  have val := arg.snd.price (h.slots s)
  obtain ⟨p,hp,le⟩ := val.size.num.add val.size.den
  refine ⟨fun i => p (bits (src i)),⟨p,hp,fun _ => Nat.le_refl _⟩,?_⟩
  intro i r hr
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hr
  exact (fits_places _).mono (le ⟨i,⟨k,hk⟩⟩)

theorem Fast.sum (h : Fast src x (fun i => row fraction (l i))) (s : Space src x) :
    Fraction src x (fun i => total _root_.id (l i)) := by
  obtain ⟨d,cap,val⟩ := h.uniform s
  have len := h.len s
  have top := cap.add (Bound.const _ 1)
  refine ⟨h.suffix len (fun _ xs => fraction (total _root_.id xs))
    (Fast.fixed _ _ (fraction 0)) ?_,Precision.of_small (top.mul len)
      (fun i => Bit.Small.sum (val i))⟩
  let ix (j : Slots l) := j.1
  let env (j : Slots l) := Data.pair (x j.1) (.pair (row fraction (item l j :: after l j))
    (fraction (total _root_.id (after l j))))
  have arg := Fast.id (fun j : Slots l => src j.1) env
  have a : Fraction (fun j : Slots l => src j.1) env (item l) :=
    ⟨arg.snd.fst.uncons.fst,Precision.of_small (cap.pull ix) (fun j => val _ _ (item_mem l j))⟩
  have b : Fraction (fun j : Slots l => src j.1) env (fun j => total _root_.id (after l j)) :=
    ⟨arg.snd.snd,Precision.of_small ((top.pull ix).mul len.after)
      (fun j => Bit.Small.sum (fun _ hr => val _ _ (after_sub l j hr)))⟩
  exact (a.add b).run

theorem total_map (l : List α) (f : α → Rat) :
    total id (l.map f) = total f l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,total,total,ih];rfl

theorem Fast.total (h : Fast src x (fun i => row e (xs i))) (s : Space src x)
    (f : ι → α → Rat)
    (step : Fast (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (e (item xs j))) (fun j => fraction (f j.1 (item xs j)))) :
    Fraction src x (fun i => KMST.total (f i) (xs i)) :=
  ((h.map (h.len s) fraction f step).sum s).congr (fun _ => total_map _ _)

theorem Decides.priceEq {a b : ι → Rat} (l : Fraction src x a) (r : Fraction src x b) :
    Decides src x (fun i => a i = b i) :=
  ((priceLE l r).and (priceLE r l)).congr (by intro i;grind)

theorem Fast.fromSmall {n : ι → Nat} (h : Fast src x (fun i => .atom (n i))) (cap : Bound src n) :
    Value src x n := by
  have len : Bound src (fun i => RAM.width (n i)) := cap.mono (by
    intro i
    by_cases z : n i = 0
    · simp [z]
    apply width_le
    exact Nat.lt_two_pow_self)
  refine ⟨h.iterate cap wide (fun _ j => j) (Fast.fixed _ _ (wide 0)) ?_,len⟩
  have env := Fast.id (fun j : Steps n => src j.1)
    (fun j => .pair (x j.1) (wide j.2.val))
  have small : Value (fun j : Steps n => src j.1)
      (fun j => .pair (x j.1) (wide j.2.val)) (fun j => j.2.val) :=
    ⟨env.snd,(len.pull (fun j : Steps n => j.1)).smaller (fun j => Nat.le_of_lt j.2.isLt)⟩
  exact (small.add (.const _ _ 1)).run

end KMST.RAM
