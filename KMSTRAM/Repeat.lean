import KMSTRAM.Combine

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Counted loops. The counter occupies the caller's register while
the body works on the value in the next one. -/
namespace KMST.RAM
open WordRAM
set_option autoImplicit false

def dec (j : Nat) := Stmt.assign j (.bin .sub (.reg j) (.const 1))
def oneStep (c : Code) (j : Nat) := Stmt.seq (c.stmt (j+1)) (dec j)
def repeatBody (c : Code) (j : Nat) := Stmt.loop (.reg j) (oneStep c j)

def Code.repeat (c : Code) : Code where
  stmt j := .seq (.assign (j+1) (.load (off j 1)))
    (.seq (.assign j (.load (.reg j)))
      (.seq (repeatBody c j) (.assign j (.reg (j+1)))))
  det j := ⟨trivial,trivial,⟨c.det (j+1),trivial⟩,trivial⟩

inductive Chain (w : Nat) (c : Code) (a : Nat) : Nat → Data → Data → Prop
  | nil (u : Data) : Chain w c a 0 u u
  | step {m : Nat} {u v z : Data} (one : Computes w c u v a) (tail : Chain w c a m v z) :
      Chain w c a (m+1) u z

variable {w a n j : Nat} {s : State} {x y : Data} {c : Code}

theorem dec_run (pos : 0 < j) (room : s.regs 0+1 < 2^w) (eq : s.regs j = n+1) (fits : n < 2^w) :
    Run w (dec j) s (setR s j n) 4 ∧ Frame j s (setR s j n) 0 ∧
    (setR s j n).regs j = n ∧ (Holds s (j+1) x → Holds (setR s j n) (j+1) x) := by
  have cap : n < 2^w → Run w (dec j) s (setR s j n) 4 := by
    intro h
    have ev : (Expr.bin .sub (.reg j) (.const 1)).eval w s = some n := by
      simp [Expr.eval,eq,show 1 < 2^w by omega,BinOp.eval,h]
    exact Run.assign _ ev
  have f := Frame.save s pos n
  refine ⟨cap fits,f,by simp [setR],?_⟩
  intro val
  rw [Holds,show (setR s j n).regs (j+1) = s.regs (j+1) by simp [setR]]
  exact f.keep val

theorem Chain.loop (h : Chain w c a n x y) (pos : 0 < j)
    (room : s.regs 0+((a+7)*n+2) < 2^w) (eq : s.regs j = n) (val : Holds s (j+1) x) (fits : n < 2^w) :
    ∃ t, Run w (repeatBody c j) s t ((a+7)*n+2) ∧
      Frame j s t ((a+7)*n+2) ∧ Holds t (j+1) y := by
  induction h generalizing s with
  | nil =>
    have ev : (Expr.reg j).eval w s = some 0 := congrArg some eq
    exact ⟨_,Run.done _ ev,(Frame.refl _ _).mono (Nat.le_refl _) (by simp),val⟩
  | @step m u v z first rest ih =>
    rw [Nat.mul_succ] at room ⊢
    obtain ⟨t,r,f,p⟩ := first (j+1) (Nat.succ_pos _) s (by omega) val
    have same := (f.regs _ pos (Nat.lt_succ_self _)).trans eq
    obtain ⟨d,g,next,stored⟩ := dec_run (w := w) (x := v) pos (by have := f.size;omega)
      same (by omega)
    obtain ⟨q,run,fr,out⟩ := ih (by have := f.size;have := g.size;omega) next (stored p) (by omega)
    have ev : (Expr.reg j).eval w s = some (m+1) := congrArg some eq
    have body : Run w (oneStep c j) s (setR t j m) (a+4+1) := r.seq d
    have total : Run w (repeatBody c j) s q (1+(a+4+1)+((a+7)*m+2)+1) :=
      Run.more ev (Nat.succ_ne_zero _) body run
    have kept := ((f.mono (Nat.le_succ _) (Nat.le_refl _)).trans g).trans fr
    exact ⟨_,total.mono (by omega),kept.mono (Nat.le_refl _) (by omega),out⟩

theorem Chain.compute (h : Chain w c a n x y) (fits : n < 2^w) :
    Computes w c.repeat (.pair (.atom n) x) y ((a+7)*n+15) := by
  intro j pos s room val
  obtain ⟨limit,head,tail⟩ := val
  let v := s.mem (s.regs j+1)
  let t := setR s (j+1) v
  let q := setR t j n
  have ev : (Expr.load (off j 1)).eval w s = some v := by
    rw [Expr.eval,off_eval (by omega)];rfl
  have r : Run w (.assign (j+1) (.load (off j 1))) s t 5 := Run.assign _ ev
  have f : Frame j s t 0 := (Frame.save s (Nat.succ_pos j) v).mono (Nat.le_succ _) (Nat.le_refl _)
  have z : (Expr.load (.reg j)).eval w t = some n := by
    change some (s.mem (t.regs j)) = some n
    rw [show t.regs j = s.regs j by simp [t,setR],show s.mem (s.regs j) = n from head]
  have r' : Run w (.assign j (.load (.reg j))) t q 3 := Run.assign _ z
  have g : Frame j t q 0 := Frame.save _ pos _
  have start : Holds q (j+1) x := by
    rw [Holds,show q.regs (j+1) = v by simp [q,t,setR]]
    exact (f.trans g).keep tail
  obtain ⟨u,go,frame,out⟩ := h.loop pos (s := q) (by have := f.size;have := g.size;omega)
    (by simp [q,setR]) start fits
  have endRun : Run w (.assign j (.reg (j+1))) u (setR u j (u.regs (j+1))) 2 := Run.assign _ rfl
  have endFrame := Frame.save u pos (u.regs (j+1))
  exact ⟨_,(r.seq (r'.seq (go.seq endRun))).mono (by omega),
    (((f.trans g).trans frame).trans endFrame).mono (Nat.le_refl _) (by omega),
    save_holds pos out⟩

end KMST.RAM
