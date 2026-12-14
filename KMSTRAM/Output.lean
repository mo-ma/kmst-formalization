import KMSTRAM.Transfer

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open WordRAM
set_option autoImplicit false

def reset : Stmt := .assign 3 (.const 0)

def writeWords : Stmt :=
  .seq (.assign 1 (.load (.reg 2))) (.seq reset (.seq (.loop guard emit)
    (.seq reset (.seq (.loop guard copy) (.ret (.reg 1))))))

theorem write_det : writeWords.NoRand := by
  simp [writeWords,reset,emit,copy,inc,Stmt.NoRand]

variable {s : State} {a w : Nat} {xs : List Nat}

theorem Block.output (h : Block s 0 xs) : (List.range xs.length).map s.mem = xs := by
  apply List.ext_getElem
  · simp
  intro i _ hi
  simpa using h i hi

theorem reset_run (s : State) (w : Nat) : Run w reset s (setR s 3 0) 2 := by
  have h : (Expr.const 0).eval w s = some 0 := by simp [Expr.eval,Nat.pow_pos]
  exact Run.assign _ h

theorem write_run (h : Holds s 2 (words xs)) (room : s.regs 0+xs.length+2 < 2^w) :
    ∃ t, Finishes w writeWords s t (.returned xs.length) (42*xs.length+22) ∧
      Block t 0 xs := by
  let r := setR s 1 xs.length
  let l := setR r 3 0
  have read : (Expr.load (.reg 2)).eval w s = some xs.length :=
    congrArg some (stored_length h)
  have first : Run w (.assign 1 (.load (.reg 2))) s r 3 := Run.assign _ read
  have keep : Holds r 2 (words xs) := by
    rw [Holds,show r.regs 2 = s.regs 2 by simp [r,setR]]
    exact (Frame.save s (show 0 < 1 by decide) xs.length).keep h
  have cur : Cursor l (s.regs 0) 0 xs := by constructor <;> simp [l,r,setR]
  have input : fromHeap l 0 xs :=
    (Frame.save r (show 0 < 3 by decide) 0).holds (by decide) (by decide) keep
  obtain ⟨t,buffer,top,count,out,_⟩ := transfer (emit_writer _ w) (by omega) cur input (by omega)
  let u := setR t 3 0
  have next : Cursor u (s.regs 0) 0 xs := by
    constructor <;> simp [u,setR,top,count,cur.count]
  have copyInput : fromBuffer (s.regs 0) u 0 xs := out
  obtain ⟨v,finish,_,len,res,_⟩ := transfer (copy_writer _ w) (by omega) next copyInput (by omega)
  have val : (Expr.reg 1).eval w v = some xs.length := by
    rw [Expr.eval,len,next.count,Nat.zero_add]
  have last : Finishes w (.ret (.reg 1)) v v (.returned xs.length) 2 := ret val
  have bill := first.thenFinish ((reset_run r w).thenFinish
    (buffer.thenFinish ((reset_run t w).thenFinish (finish.thenFinish last))))
  exact ⟨_,bill.mono (by omega),res⟩

end KMST.RAM
