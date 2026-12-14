import KMSTRAM.Rows

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A bounded recursive calculation with one recursive call per level.
Save the descent states in a list and then combine results in reverse
order. The stack is ordinary allocated WordRAM data. -/
namespace KMST.RAM
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {n : ι → Nat}

def stack (s : Nat → Data) : Nat → List Data
  | 0 => []
  | k+1 => s k :: stack s k

theorem stack_length (s : Nat → Data) (k : Nat) : (stack s k).length = k := by
  induction k <;> simp_all [stack]

def down (s : Nat → Data) (j : Nat) :=
  Data.pair (s j) (row id (stack s j))

def back (s t : Nat → Data) (j : Nat) :=
  Data.pair (t j) (row id (stack s j))

theorem Fast.descend (count : Fast src x (fun i => .atom (n i))) (cap : Bound src n)
    (s : ι → Nat → Data)
    (init : Fast src x (fun i => s i 0))
    (step : Fast (fun j : Steps n => src j.1)
      (fun j => s j.1 j.2.val) (fun j => s j.1 (j.2.val+1))) :
    Fast src x (fun i => down (s i) (n i)) := by
  refine count.loop cap (fun i k => down (s i) k)
    (init.pair (Fast.nil _ _ _root_.id)) ?_
  have h := Fast.id (fun j : Steps n => src j.1) (fun j => down (s j.1) j.2.val)
  unfold down at h
  have len : Bound (fun j : Steps n => src j.1)
      (fun j => (stack (s j.1) j.2.val).length) := by
    refine (cap.pull (fun j : Steps n => j.1)).mono ?_
    intro j
    rw [stack_length]
    exact Nat.le_of_lt j.2.isLt
  have store := Fast.cons (e := _root_.id) (a := fun j : Steps n => s j.1 j.2.val)
    h.fst h.snd len
  exact (h.fst.comp step).pair store

def opposite (j : Steps n) : Steps n :=
  ⟨j.1,⟨n j.1-(j.2.val+1),by have := j.2.isLt;omega⟩⟩

theorem Fast.ascend (count : Fast src x (fun i => .atom (n i))) (cap : Bound src n)
    (s t : ι → Nat → Data)
    (init : Fast src x (fun i => back (s i) (t i) (n i)))
    (join : Fast (fun j : Steps n => src j.1)
      (fun j => .pair (s j.1 j.2.val) (t j.1 (j.2.val+1))) (fun j => t j.1 j.2.val)) :
    Fast src x (fun i => t i 0) := by
  let r i k := back (s i) (t i) (n i-k)
  have z := count.loop cap r init (by
    have same := Fast.id (fun j : Steps n => src j.1) (fun j => r j.1 j.2.val)
    have view := same.congr (z := fun j => back (s j.1) (t j.1) ((opposite j).2.val+1))
      (by
        intro j
        unfold r opposite
        have h : j.2.val < n j.1 := j.2.isLt
        dsimp
        rw [show n j.1 - (j.2.val+1) + 1 = n j.1-j.2.val by omega])
    unfold back at view
    simp only [stack] at view
    have vals := view.snd.uncons
    exact ((vals.fst.pair view.fst).comp (join.pull opposite)).pair vals.snd)
  simp only [r,Nat.sub_self,back] at z
  exact z.fst

theorem Fast.recurse (count : Fast src x (fun i => .atom (n i))) (cap : Bound src n)
    (s t : ι → Nat → Data)
    (init : Fast src x (fun i => s i 0))
    (step : Fast (fun j : Steps n => src j.1)
      (fun j => s j.1 j.2.val) (fun j => s j.1 (j.2.val+1)))
    (base : Fast src (fun i => s i (n i)) (fun i => t i (n i)))
    (join : Fast (fun j : Steps n => src j.1)
      (fun j => .pair (s j.1 j.2.val) (t j.1 (j.2.val+1))) (fun j => t j.1 j.2.val)) :
    Fast src x (fun i => t i 0) := by
  have d := count.descend cap s init step
  unfold down at d
  exact count.ascend cap s t ((d.fst.comp base).pair d.snd) join

end KMST.RAM
