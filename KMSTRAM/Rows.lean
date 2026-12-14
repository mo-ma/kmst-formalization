import KMSTRAM.Iterate

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

variable {ι α β : Type} {src : ι → List Nat} {x y : ι → Data}
  {a : ι → α} {xs : ι → List α} {e : α → Data}

def row (e : α → Data) : List α → Data
  | [] => .pair (.atom 0) (.atom 0)
  | a :: as => .pair (.atom (as.length+1)) (.pair (e a) (row e as))

theorem row_words (xs : List Nat) : row Data.atom xs = words xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [row,words,ih]

theorem Fast.length (h : Fast src x (fun i => row e (xs i))) :
    Fast src x (fun i => .atom (xs i).length) := by
  let payload (l : List α) := match l with
    | [] => Data.atom 0
    | b::bs => Data.pair (e b) (row e bs)
  have split : Fast src x (fun i => .pair (.atom (xs i).length) (payload (xs i))) :=
    h.congr (by intro i;cases xs i <;> rfl)
  exact split.fst

theorem Fast.nil (src : ι → List Nat) (x : ι → Data) (e : α → Data) :
    Fast src x (fun _ => row e []) := Fast.fixed _ _ _

theorem Fast.cons (head : Fast src x (fun i => e (a i)))
    (tail : Fast src x (fun i => row e (xs i))) (cap : Bound src (fun i => (xs i).length)) :
    Fast src x (fun i => row e (a i :: xs i)) := by
  simp only [row]
  exact (tail.length.succ cap).pair (head.pair tail)

theorem Fast.uncons (h : Fast src x (fun i => row e (a i :: xs i))) :
    Fast src x (fun i => .pair (e (a i)) (row e (xs i))) := by
  simp only [row] at h
  exact h.snd

abbrev Slots (xs : ι → List α) := Steps (fun i => (xs i).length)

def item (xs : ι → List α) (j : Slots xs) := (xs j.1)[j.2.val]'j.2.isLt

theorem item_mem (xs : ι → List α) (j : Slots xs) : item xs j ∈ xs j.1 := List.getElem_mem _

def partialFold (xs : ι → List α) (f : ι → β → α → β) (z : ι → β) (i : ι) (k : Nat) :=
  ((xs i).take k).foldl (f i) (z i)

theorem Fast.fold (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length))
    (out : β → Data) (f : ι → β → α → β) (z : ι → β)
    (init : Fast src x (fun i => out (z i)))
    (step : Fast (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (.pair (out (partialFold xs f z j.1 j.2.val)) (e (item xs j))))
      (fun j => out (f j.1 (partialFold xs f z j.1 j.2.val) (item xs j)))) :
    Fast src x (fun i => out ((xs i).foldl (f i) (z i))) := by
  let s i k := Data.pair (x i) (.pair (out (partialFold xs f z i k)) (row e ((xs i).drop k)))
  have start : Fast src x (fun i => s i 0) := by
    simpa [s,partialFold] using (Fast.id src x).pair (init.pair h)
  have one : Fast (fun j : Slots xs => src j.1)
      (fun j => s j.1 j.2.val) (fun j => s j.1 (j.2.val+1)) := by
    have same := Fast.id (fun j : Slots xs => src j.1) (fun j => s j.1 j.2.val)
    unfold s at same
    have rem : Fast _ _ (fun j : Slots xs => row e
        (item xs j :: (xs j.1).drop (j.2.val+1))) :=
      same.snd.snd.congr (by intro j;rw [item,List.getElem_cons_drop])
    have parts := rem.uncons
    have tick := (same.fst.pair (same.snd.fst.pair parts.fst)).comp step
    refine (same.fst.pair (tick.pair parts.snd)).congr ?_
    intro j
    unfold s partialFold item
    rw [List.take_succ_eq_append_getElem j.2.isLt,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have result := h.length.loop cap s start one
  unfold s at result
  exact result.snd.fst.congr (by intro i;simp [partialFold])

end KMST.RAM
