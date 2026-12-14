import KMSTRAM.PrizeJob

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {α β : Type} {xs : ι → List α} {e : α → Data} {v : ι → α} {M : Nat}

theorem Counter.min (a : Counter src x n) (b : Counter src x k) :
    Counter src x (fun j => Min.min (n j) (k j)) :=
  ⟨((Decides.le a.run b.run).branch a.run b.run).congr (by
    intro j
    split <;> rename_i cmp
    · rw [Nat.min_eq_left cmp]
    · rw [Nat.min_eq_right (show k j ≤ n j by omega)]),a.bound.mono (fun _ => Nat.min_le_left _ _)⟩

theorem Bound.enum (cap : Bound src (fun j => (xs j).length)) (le : ∀ j, n j ≤ M) :
    Bound src (fun j => (Test.words (xs j) (n j)).length) :=
  ((cap.add (.const _ 1)).pow M).mono (fun j => Nat.le_trans (Test.words_size _ _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le j)))

theorem Fast.wordsStep (list : Fast src x (fun j => row e (xs j)))
    (cap : Bound src (fun j => (xs j).length)) (le : ∀ j, n j ≤ M)
    (prev : Fast src x (fun j => row (row e) (Test.words (xs j) (n j)))) :
    Fast src x (fun j => row (row e) (Test.words (xs j) (n j+1))) := by
  let us j := Test.words (xs j) (n j)
  let ix (m : Slots us) := m.1
  let fn j (w : List α) := (xs j).map (fun a => a :: w)
  have size : Bound (fun m : Slots us => src m.1)
      (fun m => (fn m.1 (item us m)).length) := (cap.pull ix).mono (by simp [fn,ix])
  have len := cap.enum le
  have more := prev.flatMap len (row e) fn size (by
    let env (m : Slots us) := Data.pair (x m.1) (row e (item us m))
    let alphabet (m : Slots us) := xs m.1
    have arg := Fast.id (fun m : Slots us => src m.1) env
    have vals := arg.fst.comp (list.pull ix)
    refine vals.map (cap.pull ix) (row e) (fun m a => a :: item us m) ?_
    have inner := Fast.id (fun u : Slots alphabet => src u.1.1)
      (fun u => .pair (env u.1) (e (item alphabet u)))
    have bound : Bound (fun u : Slots alphabet => src u.1.1) (fun u => (item us u.1).length) :=
      (Bound.const _ M).mono (fun u => Nat.le_trans
        (Test.words_iff.mp (item_mem us u.1)).2 (le u.1.1))
    exact Fast.cons (a := item alphabet) inner.snd inner.fst.snd bound)
  exact Fast.cons (a := fun _ => []) (Fast.nil _ _ e) more (len.flat fn size)

theorem Fast.enumerate (list : Fast src x (fun j => row e (xs j)))
    (cap : Bound src (fun j => (xs j).length)) (count : Counter src x n) (le : ∀ j, n j ≤ M) :
    Fast src x (fun j => row (row e) (Test.words (xs j) (n j))) := by
  let ix (m : Steps n) := m.1
  let words j m := Test.words (xs j) m
  have arg := Fast.id (fun m : Steps n => src m.1)
    (fun m => .pair (x m.1) (row (row e) (words m.1 m.2.val)))
  refine count.run.iterate count.bound (row (row e)) words (Fast.fixed _ _ (row (row e) [[]])) ?_
  exact (arg.fst.comp (list.pull ix)).wordsStep (n := fun m => m.2.val) (cap.pull ix)
    (fun m => Nat.le_trans (Nat.le_of_lt m.2.isLt) (le m.1)) arg.snd

end KMST.RAM
