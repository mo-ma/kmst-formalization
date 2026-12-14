import KMSTRAM.Shore

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {α β : Type} {e : α → Data} {d : β → Data}

def stream (emitOne : α → Option β) (next : α → α) : Nat → α → List β
  | 0, _ => []
  | m+1, a => match emitOne a with
    | none => []
    | some b => b :: stream emitOne next m (next a)

theorem stream_size (emitOne : α → Option β) (next : α → α) (m : Nat) (a : α) :
    (stream emitOne next m a).length ≤ m := by
  induction m generalizing a with
  | zero => simp [stream]
  | succ m ih =>
    rw [stream]
    cases emitOne a with
    | none => simp
    | some => exact Nat.succ_le_succ (ih _)

def advanceN (f : α → α) (a : α) : Nat → α
  | 0 => a
  | m+1 => f (advanceN f a m)

def streamEnv (x : ι → Data) (e : α → Data) (f : ι → α → α) (a : ι → α) (m : Steps n) :=
  Data.pair (x m.1) (e (advanceN (f m.1) (a m.1) m.2.val))

theorem Counter.stream (count : Counter src x n) (a : ι → α) (e : α → Data) (d : β → Data)
    (emitOne : ι → α → Option β) (next : ι → α → α) (init : Fast src x (fun j => e (a j)))
    (step : Fast (fun m : Steps n => src m.1) (streamEnv x e next a)
      (fun m => e (next m.1 (advanceN (next m.1) (a m.1) m.2.val))))
    (output : Fast (fun m : Steps n => src m.1) (streamEnv x e next a)
      (fun m => optional d (emitOne m.1 (advanceN (next m.1) (a m.1) m.2.val)))) :
    Fast src x (fun j => row d (RAM.stream (emitOne j) (next j) (n j) (a j))) := by
  let ix (m : Steps n) := m.1
  let state j r := advanceN (next j) (a j) r
  let env j r := Data.pair (x j) (e (state j r))
  let rest j r := RAM.stream (emitOne j) (next j) (n j-r) (state j r)
  have arg := Fast.id (fun m : Steps n => src m.1) (streamEnv x e next a)
  have run := count.run.recurse count.bound env (fun j r => row d (rest j r))
    ((Fast.id src x).pair init) (arg.fst.pair step) (by
      exact (Fast.nil _ _ d).congr (by intro j;simp [rest,RAM.stream])) (by
      have both := Fast.id (fun m : Steps n => src m.1)
        (fun m => .pair (env m.1 m.2.val) (row d (rest m.1 (m.2.val+1))))
      have head := both.fst.comp output
      have len : Bound (fun m : Steps n => src m.1)
          (fun m => (rest m.1 (m.2.val+1)).length) := (count.bound.pull ix).mono
        (fun m => Nat.le_trans (stream_size _ _ _ _) (Nat.sub_le _ _))
      have cons := head.optList.append ((Bound.const _ 1).mono (by
        intro m
        exact Option.length_toList_le)) both.snd len
      refine (head.isSome.branch cons (Fast.nil _ _ d)).congr ?_
      intro m
      have eq : n m.1 - m.2.val = n m.1 - (m.2.val+1)+1 := by have := m.2.isLt;omega
      dsimp only [rest,state]
      conv => rhs;rw [eq,RAM.stream]
      cases emitOne m.1 (advanceN (next m.1) (a m.1) m.2.val) <;> rfl)
  exact run.congr (by intro j;simp [rest,state,advanceN])

end KMST.RAM
