import KMSTRAM.Output

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open WordRAM
set_option autoImplicit false

def wrap (c : Code) : Program := ⟨[.seq readWords (.seq (c.stmt 2) writeWords)]⟩

theorem wrap_det (c : Code) : (wrap c).IsDeterministic := by
  intro s hs
  simp only [wrap,List.mem_singleton] at hs
  subst s
  exact ⟨read_det,c.det 2,write_det⟩

variable {c : Code} {body : Stmt} {xs ys : List Nat} {t : State} {w b : Nat}

theorem call_run (runBody : Finishes w body (entry xs) t (.returned ys.length) b)
    (out : Block t 0 ys) (size : xs.length < 2^w) (ω : Nat → Bool) :
    ∃ k ≤ b+2, RunsTo w ⟨[body]⟩ xs ω ys k := by
  obtain ⟨k,le,go⟩ := runBody
  have r := go ⟨[body]⟩ ω (b+1) (Nat.lt_succ_self _)
  unfold entry at r
  refine ⟨1+k+1,by omega,b+2,?_⟩
  unfold run
  rw [exec]
  simp only [evalArgs,Expr.eval,if_pos size,List.getElem?_cons_zero,r,
    argsSize,Expr.size,Nat.add_zero,Function.update_self,out.output]

theorem wrap_run (impl : Computes w c (words xs) (words ys) b)
    (room : 5*xs.length+b+ys.length+4 < 2^w) (ω : Nat → Bool) :
    ∃ k ≤ 52*xs.length+b+42*ys.length+49, RunsTo w (wrap c) xs ω ys k := by
  obtain ⟨s,read,top,input⟩ := read_run (w := w) xs (by omega)
  obtain ⟨u,inner,frame,h⟩ := impl 2 (by decide) s (by omega) input
  obtain ⟨v,write,out⟩ := write_run (w := w) h (by have := frame.size;omega)
  obtain ⟨k,hk,r⟩ := call_run (read.thenFinish (inner.thenFinish write)) out (by omega) ω
  exact ⟨k,by omega,r⟩

theorem roundtrip (xs : List Nat) (room : 6*xs.length+5 < 2^w) (ω : Nat → Bool) :
    ∃ k ≤ 94*xs.length+50, RunsTo w (wrap Code.id) xs ω xs k := by
  obtain ⟨k,hk,r⟩ := wrap_run (pass w (words xs)) (by omega) ω
  exact ⟨k,by omega,r⟩

end KMST.RAM
