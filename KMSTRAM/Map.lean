import KMSTRAM.Rows

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

variable {ι α β : Type} {src : ι → List Nat} {x : ι → Data}
  {xs ys : ι → List α} {e : α → Data}

theorem cons_fold (f : α → β) (l : List α) (r : List β) :
    l.foldl (fun t a => f a :: t) r = (l.map f).reverse ++ r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem Fast.revMapAppend (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length))
    (d : β → Data) (f : ι → α → β) (zs : ι → List β)
    (tail : Fast src x (fun i => row d (zs i)))
    (bound : Bound src (fun i => (zs i).length))
    (step : Fast (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (e (item xs j))) (fun j => d (f j.1 (item xs j)))) :
    Fast src x (fun i => row d (((xs i).map (f i)).reverse ++ zs i)) := by
  let fn := fun (i : ι) (t : List β) (a : α) => f i a :: t
  have size : Bound (fun j : Slots xs => src j.1)
      (fun j => (partialFold xs fn zs j.1 j.2.val).length) := by
    refine ((cap.add bound).pull (fun j : Slots xs => j.1)).mono ?_
    intro j
    simp [partialFold,fn]
  have fold := h.fold cap (row d) fn zs tail (by
    let env := fun j : Slots xs => Data.pair (x j.1)
      (.pair (row d (partialFold xs fn zs j.1 j.2.val)) (e (item xs j)))
    have same := Fast.id (fun j : Slots xs => src j.1) env
    have hd := (same.fst.pair same.snd.snd).comp step
    exact Fast.cons (a := fun j => f j.1 (item xs j)) hd same.snd.fst size)
  exact fold.congr (by intro i;simp only [fn,cons_fold])

theorem Fast.revAppend (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length))
    (tail : Fast src x (fun i => row e (ys i)))
    (bound : Bound src (fun i => (ys i).length)) :
    Fast src x (fun i => row e ((xs i).reverse ++ ys i)) := by
  have z := h.revMapAppend cap e (fun _ => _root_.id) ys tail bound (Fast.id _ _).snd
  exact z.congr (by intro i;simp)

theorem Fast.reverse (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length)) :
    Fast src x (fun i => row e (xs i).reverse) := by
  have z := h.revAppend cap (ys := fun _ => []) (Fast.nil _ _ _) (Bound.const _ 0)
  exact z.congr (by intro i;simp)

theorem Fast.append (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length))
    (tail : Fast src x (fun i => row e (ys i)))
    (bound : Bound src (fun i => (ys i).length)) :
    Fast src x (fun i => row e (xs i ++ ys i)) := by
  have z := (h.reverse cap).revAppend (cap.mono (by simp)) tail bound
  exact z.congr (by intro i;simp)

theorem Fast.map (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length))
    (d : β → Data) (f : ι → α → β)
    (step : Fast (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (e (item xs j))) (fun j => d (f j.1 (item xs j)))) :
    Fast src x (fun i => row d ((xs i).map (f i))) := by
  have z := h.revMapAppend cap d f (fun _ => []) (Fast.nil _ _ _) (Bound.const _ 0) step
  exact (z.reverse (cap.mono (by simp))).congr (by intro i;simp)

end KMST.RAM
