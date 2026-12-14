import KMSTRAM.Stack
import KMSTRAM.Map

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]
set_option autoImplicit false

namespace KMST.RAM

variable {ι α β : Type} {src : ι → List Nat} {x : ι → Data}
  {xs : ι → List α} {e : α → Data}

def after (xs : ι → List α) (j : Slots xs) := (xs j.1).drop (j.2.val+1)

theorem at_slot (xs : ι → List α) (j : Slots xs) :
    item xs j :: after xs j = (xs j.1).drop j.2.val := List.getElem_cons_drop j.2.isLt

theorem after_sub (xs : ι → List α) (j : Slots xs) : after xs j ⊆ xs j.1 :=
  List.drop_subset _ _

theorem Bound.after (h : Bound src (fun i => (xs i).length)) :
    Bound (fun j : Slots xs => src j.1) (fun j => (RAM.after xs j).length) :=
  (h.pull (fun j : Slots xs => j.1)).mono (by simp [RAM.after])

theorem Fast.suffix (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length))
    (f : ι → List α → Data) (nil : Fast src x (fun i => f i []))
    (step : Fast (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (.pair (row e (item xs j :: after xs j)) (f j.1 (after xs j))))
      (fun j => f j.1 (item xs j :: after xs j))) :
    Fast src x (fun i => f i (xs i)) := by
  let s i k := Data.pair (x i) (row e ((xs i).drop k))
  let t i k := f i ((xs i).drop k)
  have run := h.length.recurse cap s t
    (by simpa [s] using (Fast.id src x).pair h)
    (by
      have arg := Fast.id (fun j : Slots xs => src j.1) (fun j => s j.1 j.2.val)
      unfold s at arg
      have view := arg.snd.congr (z := fun j => row e (item xs j :: after xs j))
        (fun j => congrArg (row e) (at_slot xs j).symm)
      exact arg.fst.pair view.uncons.snd)
    (by
      have arg := Fast.id src (fun i => s i (xs i).length)
      exact (arg.fst.comp nil).congr (by intro i;simp [t]))
    (by
      have arg := Fast.id (fun j : Slots xs => src j.1)
        (fun j => Data.pair (s j.1 j.2.val) (t j.1 (j.2.val+1)))
      have view := arg.fst.snd.congr (z := fun j => row e (item xs j :: after xs j))
        (fun j => congrArg (row e) (at_slot xs j).symm)
      exact ((arg.fst.fst.pair (view.pair arg.snd)).comp step).congr
        (fun j => congrArg (f j.1) (at_slot xs j)))
  exact run.congr (by intro i;simp [t])

theorem Fast.foldRight (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length))
    (out : β → Data) (f : ι → α → β → β) (z : ι → β)
    (init : Fast src x (fun i => out (z i)))
    (step : Fast (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (.pair (e (item xs j))
        (out ((after xs j).foldr (f j.1) (z j.1)))))
      (fun j => out (f j.1 (item xs j) ((after xs j).foldr (f j.1) (z j.1))))) :
    Fast src x (fun i => out ((xs i).foldr (f i) (z i))) := by
  refine h.suffix cap (fun i l => out (l.foldr (f i) (z i))) init ?_
  have env := Fast.id (fun j : Slots xs => src j.1)
    (fun j => .pair (x j.1) (.pair (row e (item xs j :: after xs j))
      (out ((after xs j).foldr (f j.1) (z j.1)))))
  exact (env.fst.pair (env.snd.fst.uncons.fst.pair env.snd.snd)).comp step

end KMST.RAM
