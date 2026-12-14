import KMSTRAM.Read

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open WordRAM
set_option autoImplicit false

def Block (s : State) (a : Nat) (xs : List Nat) :=
  ∀ i (hi : i < xs.length), s.mem (a+i) = xs[i]

def guard : Expr := .bin .lt (.reg 3) (.reg 1)
def inc := Stmt.assign 3 (off 3 1)
def buf : Expr := .bin .add (.reg 0) (.reg 3)

structure Cursor (s : State) (a i : Nat) (xs : List Nat) : Prop where
  top : s.regs 0 = a
  count : s.regs 1 = i + xs.length
  idx : s.regs 3 = i

def Writer (w a b cost : Nat) (c : Stmt) (src : State → Nat → List Nat → Prop) :=
  ∀ (s : State) (i x : Nat) (xs : List Nat), Cursor s a i (x::xs) →
    src s i (x::xs) → a+i+(x::xs).length < 2^w →
    ∃ t, Run w c s t cost ∧ Cursor t a (i+1) xs ∧ src t (i+1) xs ∧
      t.mem (b+i) = x ∧ ∀ j < b+i, t.mem j = s.mem j

variable {s : State} {w a b i x cost : Nat} {xs : List Nat}
  {c : Stmt} {src : State → Nat → List Nat → Prop}

theorem Cursor.test (h : Cursor s a i xs) (ok : 1 < 2^w) :
    guard.eval w s = some (if i < i+xs.length then 1 else 0) := by
  have zero : 0 < 2^w := by omega
  simp only [guard,Expr.eval,BinOp.eval,h.idx,h.count]
  split <;> grind

theorem Cursor.addr (h : Cursor s a i xs) (room : a+i < 2^w) :
    buf.eval w s = some (a+i) := by
  simp [buf,Expr.eval,BinOp.eval,h.idx,h.top,room]

theorem transfer (write : Writer w a b cost c src) (ok : 1 < 2^w)
    (h : Cursor s a i xs) (raw : src s i xs) (room : a+i+xs.length < 2^w) :
    ∃ u, Run w (.loop guard c) s u ((cost+4)*xs.length+4) ∧
      u.regs 0 = a ∧ u.regs 1 = s.regs 1 ∧ Block u (b+i) xs ∧
      ∀ j < b+i, u.mem j = s.mem j := by
  induction xs generalizing s i with
  | nil =>
    have stop : guard.eval w s = some 0 := by simp [h.test ok]
    exact ⟨s,Run.done c stop,h.top,rfl,by simp [Block],fun _ _ => rfl⟩
  | cons x xs ih =>
    have go : guard.eval w s = some 1 := by rw [h.test ok,if_pos (by simp)]
    obtain ⟨t,r,z,input,mem,keep⟩ := write s i x xs h raw room
    rw [List.length_cons] at room ⊢
    obtain ⟨u,l,hp,ct,out,past⟩ := ih z input (by omega)
    have loop : Run w (.loop guard c) s u (3+cost+((cost+4)*xs.length+4)+1) :=
      Run.more go (by decide) r l
    rw [Nat.mul_succ]
    refine ⟨u,loop.mono (by omega),hp,?_,?_,fun j hj => (past j (by omega)).trans (keep j hj)⟩
    · rw [ct,z.count,h.count,List.length_cons];omega
    intro j hj
    rw [List.length_cons] at hj
    cases j with
    | zero => exact (past (b+i) (by omega)).trans mem
    | succ j =>
      rw [List.getElem_cons_succ,show b+i+(j+1)=b+(i+1)+j by omega]
      exact out j (by omega)

def emit : Stmt := .seq (.assign 4 (.load (off 2 1)))
  (.seq (.store buf (.load (.reg 4))) (.seq (.assign 2 (.load (off 4 1))) inc))

def copy : Stmt := .seq (.store (.reg 3) (.load buf)) inc

def fromHeap (s : State) (_ : Nat) (xs : List Nat) := Holds s 2 (words xs)
def fromBuffer (a : Nat) (s : State) (i : Nat) (xs : List Nat) := Block s (a+i) xs

theorem advance (h : Cursor s a i (x::xs)) (room : a+i+(x::xs).length < 2^w) :
    Run w inc s (setR s 3 (i+1)) 4 ∧ Cursor (setR s 3 (i+1)) a (i+1) xs := by
  have val : (off 3 1).eval w s = some (i+1) := by
    rw [off_eval (by rw [h.idx];rw [List.length_cons] at room;omega),h.idx]
  refine ⟨Run.assign _ val,?_⟩
  constructor <;> simp [setR,h.top,h.count] <;> omega

theorem emit_writer (a w : Nat) : Writer w a a 23 emit fromHeap := by
  intro s i x xs cursor input room
  rw [fromHeap,Holds,words,Stores,Stores] at input
  obtain ⟨bound,_,limit,head,tail⟩ := input
  let p := s.mem (s.regs 2+1)
  let l := setR s 4 p
  let r := setM l (a+i) x
  let t := setR r 2 (s.mem (p+1))
  have h0 := cursor.top
  have h1 := cursor.count
  have h3 := cursor.idx
  have val : (Expr.load (off 2 1)).eval w s = some p := by
    rw [Expr.eval,off_eval (by omega)];rfl
  have first : Run w (.assign 4 (.load (off 2 1))) s l 5 := Run.assign _ val
  have cur : Cursor l a i (x::xs) := by constructor <;> simp [l,setR,h0,h1,h3]
  have get : (Expr.load (.reg 4)).eval w l = some x := by
    have one : s.mem p = x := head
    simp [Expr.eval,l,setR,one]
  have second : Run w (.store buf (.load (.reg 4))) l r 6 :=
    Run.store (cur.addr (by omega)) get
  have low : p+1 < a := by rw [← h0];exact limit
  have addr : r.regs 4 = p := by simp [r,l,setM,setR]
  have keep (j : Nat) (hj : j < a+i) : r.mem j = s.mem j := by
    simp [r,l,setR,setM,show j ≠ a+i by omega]
  have getTail : (Expr.load (off 4 1)).eval w r = some (s.mem (p+1)) := by
    rw [Expr.eval,off_eval (by rw [addr];omega),addr,Option.map_some,keep _ (by omega)]
  have third : Run w (.assign 2 (.load (off 4 1))) r t 5 := Run.assign _ getTail
  have next : Cursor t a i (x::xs) := by constructor <;> simp [t,r,l,setR,setM,h0,h1,h3]
  obtain ⟨last,done⟩ := advance next room
  let u := setR t 3 (i+1)
  have frame : Frame 1 s u 0 := by
    have eq := done.top
    refine ⟨by rw [h0,eq];omega,by rw [h0,eq];omega,fun j hj => keep _ (by omega),?_⟩
    intros;omega
  refine ⟨u,first.seq (second.seq (third.seq last)),done,?_,?_,keep⟩
  · rw [fromHeap,Holds,show u.regs 2 = s.mem (p+1) by simp [u,t,setR]]
    exact frame.keep tail
  change r.mem (a+i) = _
  simp [r,setM]

theorem copy_writer (a w : Nat) : Writer w a 0 11 copy (fromBuffer a) := by
  intro s i x xs h input room
  let r := setM s i x
  have head := input 0 (by simp)
  rw [Nat.add_zero,List.getElem_cons_zero] at head
  have ev : (Expr.load buf).eval w s = some x := by
    rw [Expr.eval,h.addr (by omega),Option.map_some,head]
  have addr : (Expr.reg 3).eval w s = some i := congrArg some h.idx
  have first : Run w (.store (.reg 3) (.load buf)) s r 6 := Run.store addr ev
  have cur : Cursor r a i (x::xs) := ⟨h.top,h.count,h.idx⟩
  obtain ⟨last,done⟩ := advance cur room
  rw [Nat.zero_add]
  refine ⟨_,first.seq last,done,?_,by simp [setR,r,setM],?_⟩
  · intro j hj
    have hv := input (j+1) (by rw [List.length_cons];omega)
    rw [List.getElem_cons_succ] at hv
    change Function.update s.mem i x (a+(i+1)+j) = xs[j]
    rw [Function.update_of_ne (show a+(i+1)+j ≠ i by omega),
      show a+(i+1)+j=a+i+(j+1) by omega,hv]
  intro j hj
  simp [setR,r,setM,show j ≠ i by omega]

end KMST.RAM
