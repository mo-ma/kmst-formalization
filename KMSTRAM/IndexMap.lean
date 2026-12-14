import KMSTRAM.SplitTree

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {α β : Type} {e : α → Data} {xs : ι → List α}

theorem Fast.take (h : Fast src x (fun j => row e (xs j)))
    (idx : Fast src x (fun j => .atom (n j))) (cap : Bound src (fun j => (xs j).length)) :
    Fast src x (fun j => row e ((xs j).take (n j))) := by
  have back := h.reverse cap
  have rem := h.length.sub idx cap
  have l := back.drop rem (cap.mono (fun _ => Nat.sub_le _ _)) (by simp)
  refine (l.reverse (cap.mono (by simp))).congr ?_
  intro j
  rw [List.drop_reverse,List.reverse_reverse]
  by_cases le : n j ≤ (xs j).length
  · rw [Nat.sub_sub_self le]
  · rw [Nat.sub_eq_zero_of_le (show (xs j).length ≤ n j by omega),Nat.sub_zero,List.take_length,List.take_of_length_le (by omega)]

def indexed (x : ι → Data) (e : α → Data) (xs : ι → List α) (m : Slots xs) :=
  Data.pair (.pair (x m.1) (e (item xs m))) (.atom m.2.val)

theorem Fast.indexedSpace (h : Fast src x (fun j => row e (xs j))) (s : Space src x) :
    Space (fun m : Slots xs => src m.1) (indexed x e xs) :=
  (h.slots s).extend (Foot.atom _ (fun m => m.2.val))

theorem Fast.mapIdx (h : Fast src x (fun j => row e (xs j)))
    (cap : Bound src (fun j => (xs j).length)) (d : β → Data) (fn : ι → Nat → α → β)
    (step : Fast (fun m : Slots xs => src m.1) (indexed x e xs)
      (fun m => d (fn m.1 m.2.val (item xs m)))) :
    Fast src x (fun j => row d ((xs j).mapIdx (fn j))) := by
  let ix (m : Slots xs) := m.1
  let run j (us : List α) := us.mapIdx (fun k => fn j (k + ((xs j).length - us.length)))
  have all := h.suffix cap (fun j us => row d (run j us)) (Fast.nil _ _ d) (by
    have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1)
      (.pair (row e (item xs m :: after xs m)) (row d (run m.1 (after xs m)))))
    have len := arg.fst.comp (h.length.pull ix)
    have pos := (len.sub arg.snd.fst.length (cap.pull ix)).congr
      (z := fun m => .atom m.2.val) (by
        intro m
        rw [at_slot,List.length_drop]
        exact congrArg Data.atom (Nat.sub_sub_self (Nat.le_of_lt m.2.isLt)))
    have head := ((arg.fst.pair arg.snd.fst.uncons.fst).pair pos).comp step
    have more := Fast.cons (a := fun m => fn m.1 m.2.val (item xs m)) head arg.snd.snd
      (cap.after.mono (by simp [run]))
    refine more.congr ?_
    intro m
    have le : m.2.val < (xs m.1).length := m.2.isLt
    have eq : (xs m.1).length - (after xs m).length = m.2.val + 1 := by simp [after];omega
    have sub : (xs m.1).length - ((after xs m).length + 1) = m.2.val := by simp [after];omega
    simp only [run,List.mapIdx_cons,List.length_cons,eq,sub,Nat.zero_add]
    have plus (k : Nat) : k + (m.2.val + 1) = k + 1 + m.2.val := by omega
    simp only [plus])
  exact all.congr (by simp [run])

end KMST.RAM
