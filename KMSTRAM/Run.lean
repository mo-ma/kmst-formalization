import KMSTRAM.Width

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A compositional upper-bound calculus for the upstream interpreter.
Every derivation covers all coin streams and all sufficiently large
evaluation depths. It bounds the actual reported operation count. -/
namespace KMST.RAM
open WordRAM
set_option autoImplicit false

def Finishes (w : Nat) (c : Stmt) (s t : State) (out : Outcome) (b : Nat) :=
  ∃ k ≤ b, ∀ (p : Program) (ω : Nat → Bool) (fuel : Nat), b < fuel →
    exec w p ω fuel c s = some (out,t,k)

def Run (w : Nat) (c : Stmt) (s t : State) (b : Nat) := Finishes w c s t .normal b

def setR (s : State) (j x : Nat) := {s with regs := Function.update s.regs j x}
def setM (s : State) (j x : Nat) := {s with mem := Function.update s.mem j x}

variable {w a b x y r : Nat} {e f : Expr} {c d : Stmt} {s t u : State} {o : Outcome}

theorem Finishes.mono (h : Finishes w c s t o a) (le : a ≤ b) : Finishes w c s t o b := by
  obtain ⟨k,hk,run⟩ := h
  exact ⟨k,Nat.le_trans hk le,fun p ω f lf => run p ω f (by omega)⟩

theorem Run.mono (h : Run w c s t a) (le : a ≤ b) : Run w c s t b :=
  Finishes.mono h le

theorem Run.nop (w : Nat) (s : State) : Run w .nop s s 1 := by
  refine ⟨1,Nat.le_refl _,?_⟩
  intro p ω fuel h;cases fuel <;> first | omega | rfl

theorem Run.assign (r : Nat) (v : e.eval w s = some x) :
    Run w (.assign r e) s (setR s r x) (e.size+1) := by
  refine ⟨_,Nat.le_refl _,?_⟩
  intro p ω fuel h
  cases fuel with
  | zero => omega
  | succ n => rw [exec,v];rfl

theorem Run.store (addr : e.eval w s = some x) (value : f.eval w s = some y) :
    Run w (.store e f) s (setM s x y) (e.size+f.size+1) := by
  refine ⟨_,Nat.le_refl _,?_⟩
  intro p ω fuel h
  cases fuel with
  | zero => omega
  | succ n => rw [exec,addr,value];rfl

theorem ret (v : e.eval w s = some x) : Finishes w (.ret e) s s (.returned x) (e.size+1) := by
  refine ⟨_,Nat.le_refl _,?_⟩
  intro p ω fuel h
  cases fuel with
  | zero => omega
  | succ n => rw [exec,v]

theorem Run.thenFinish (h : Run w c s t a) (g : Finishes w d t u o b) :
    Finishes w (.seq c d) s u o (a+b+1) := by
  obtain ⟨k,hk,left⟩ := h
  obtain ⟨l,hl,right⟩ := g
  refine ⟨k+l+1,by omega,?_⟩
  intro p ω fuel hi
  cases fuel with
  | zero => omega
  | succ n => rw [exec,left p ω n (by omega)];dsimp only;rw [right p ω n (by omega)]

theorem Run.seq (h : Run w c s t a) (g : Run w d t u b) : Run w (.seq c d) s u (a+b+1) :=
  h.thenFinish g

theorem Run.cond (val : e.eval w s = some x) (go : Run w (if x = 0 then d else c) s t b) :
    Run w (.cond e c d) s t (e.size+b+1) := by
  obtain ⟨k,hk,body⟩ := go
  refine ⟨e.size+k+1,by omega,?_⟩
  intro p ω fuel hi
  cases fuel with
  | zero => omega
  | succ n => rw [exec,val];dsimp only;rw [body p ω n (by omega)]

theorem Run.done (c : Stmt) (val : e.eval w s = some 0) :
    Run w (.loop e c) s s (e.size+1) := by
  refine ⟨_,Nat.le_refl _,?_⟩
  intro p ω fuel hi
  cases fuel with
  | zero => omega
  | succ n => rw [exec,val];rfl

theorem Run.more (val : e.eval w s = some x) (ne : x ≠ 0) (h : Run w c s t a)
    (g : Run w (.loop e c) t u b) : Run w (.loop e c) s u (e.size+a+b+1) := by
  obtain ⟨k,hk,left⟩ := h
  obtain ⟨l,hl,right⟩ := g
  refine ⟨e.size+k+l+1,by omega,?_⟩
  intro p ω fuel hi
  cases fuel with
  | zero => omega
  | succ n =>
    rw [exec,val];dsimp only
    rw [if_neg ne,left p ω n (by omega)];dsimp only;rw [right p ω n (by omega)]

end KMST.RAM
