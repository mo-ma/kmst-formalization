import KMSTRAM.Filter

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

variable {ι α : Type} {src : ι → List Nat} {x : ι → Data}
  {xs : ι → List α} {e : α → Data} {n : ι → Nat} {a : ι → α}

theorem Fast.find (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length)) (p : ι → α → Bool)
    (test : Decides (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (e (item xs j))) (fun j => p j.1 (item xs j))) :
    Fast src x (fun i => optional e ((xs i).find? (p i))) := by
  refine h.suffix cap (fun i l => optional e (l.find? (p i)))
    (Fast.fixed _ _ (optional e none)) ?_
  have arg := Fast.id (fun j : Slots xs => src j.1) (fun j => Data.pair (x j.1)
    (.pair (row e (item xs j :: after xs j)) (optional e ((after xs j).find? (p j.1)))))
  have head := arg.snd.fst.uncons.fst
  have flag := test.comp (arg.fst.pair head)
  refine (flag.branch (head.some (e := e) (a' := item xs)) arg.snd.snd).congr ?_
  intro j
  dsimp only
  rw [List.find?_cons]
  cases p j.1 (item xs j) <;> rfl

theorem Fast.drop (h : Fast src x (fun i => row e (xs i)))
    (idx : Fast src x (fun i => .atom (n i))) (bound : Bound src n)
    (le : ∀ i, n i ≤ (xs i).length) :
    Fast src x (fun i => row e ((xs i).drop (n i))) := by
  let s i k := row e ((xs i).drop k)
  refine idx.loop bound s (h.congr (by intro i;simp [s])) ?_
  have pos (j : Steps n) : j.2.val < (xs j.1).length := Nat.lt_of_lt_of_le j.2.isLt (le _)
  have arg := Fast.id (fun j : Steps n => src j.1) (fun j => s j.1 j.2.val)
  have view := arg.congr (z := fun j => row e ((xs j.1)[j.2.val]'(pos j) ::
    (xs j.1).drop (j.2.val+1))) (fun j => congrArg (row e) (List.getElem_cons_drop (pos j)).symm)
  exact view.uncons.snd

theorem Fast.nth (h : Fast src x (fun i => row e (xs i)))
    (idx : Fast src x (fun i => .atom (n i))) (cap : Bound src (fun i => (xs i).length))
    (lt : ∀ i, n i < (xs i).length) :
    Fast src x (fun i => e ((xs i)[n i]'(lt i))) := by
  have rem := h.drop idx (cap.mono (fun i => Nat.le_of_lt (lt i))) (fun i => Nat.le_of_lt (lt i))
  have view := rem.congr (z := fun i => row e ((xs i)[n i]'(lt i) :: (xs i).drop (n i+1)))
    (fun i => congrArg (row e) (List.getElem_cons_drop (lt i)).symm)
  exact view.uncons.fst

theorem Fast.getD (h : Fast src x (fun i => row e (xs i)))
    (idx : Fast src x (fun i => .atom (n i))) (cap : Bound src (fun i => (xs i).length))
    (fallback : Fast src x (fun i => e (a i))) :
    Fast src x (fun i => e ((xs i).getD (n i) (a i))) := by
  refine (Decides.lt idx h.length).casesOn ?_ ?_
  · let ix (j : {i // n i < (xs i).length}) := j.val
    refine ((h.pull ix).nth (idx.pull ix) (cap.pull ix) (fun j => j.property)).congr ?_
    intro j
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem j.property]
    rfl
  let ix (j : {i // ¬ n i < (xs i).length}) := j.val
  refine (fallback.pull ix).congr ?_
  intro j
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt j.property)]
  rfl

end KMST.RAM
