import KMSTRAM.Pair

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open WordRAM
set_option autoImplicit false

def atReg (i k : Nat) (c : Code) : Stmt :=
  .seq (.assign k (.reg i)) (c.stmt k)

theorem atReg_det (i k : Nat) (c : Code) : (atReg i k c).NoRand := ⟨trivial,c.det k⟩

variable {s : State} {w a b i j k u v : Nat} {x y z : Data} {c d e : Code}

theorem Computes.atReg (h : Computes w c x y a) (pos : 0 < k)
    (room : s.regs 0 + a < 2^w) (val : Holds s i x) :
    ∃ t, Run w (RAM.atReg i k c) s t (a+3) ∧ Frame k s t a ∧ Holds t k y := by
  let r := setR s k (s.regs i)
  have f := Frame.save s pos (s.regs i)
  have cap : r.regs 0 + a < 2^w := by
    have top : r.regs 0 ≤ s.regs 0 + 0 := f.size
    omega
  obtain ⟨t,run,frame,res⟩ := h k pos r cap (save_holds pos val)
  have cp : Run w (.assign k (.reg i)) s r 2 := Run.assign k rfl
  exact ⟨_,(cp.seq run).mono (by omega),(f.trans frame).mono (Nat.le_refl _) (by omega),res⟩

def Code.both (c d : Code) : Code where
  stmt j := .seq (atReg j (j+1) c)
    (.seq (atReg j (j+2) d) (pack (j+1) (j+2) j))
  det j := ⟨atReg_det j _ _,atReg_det j _ _,pack_det _ _ _⟩

theorem Computes.both (h : Computes w c x y a) (g : Computes w d x z b) :
    Computes w (c.both d) x (.pair y z) (a+b+25) := by
  intro j pos s room val
  obtain ⟨t,r,f,p⟩ := h.atReg (Nat.succ_pos j) (by omega) val
  obtain ⟨u,l,q,v⟩ := g.atReg (Nat.succ_pos (j+1))
    (by have := f.size;omega) (f.holds pos (Nat.lt_succ_self _) val)
  obtain ⟨endState,st,fs,stored⟩ := alloc (w := w) pos (by have := f.size;have := q.size;omega)
    (q.holds (Nat.succ_pos _) (Nat.lt_succ_self _) p) v
  have ft := (f.mono (Nat.le_succ _) (Nat.le_refl _)).trans
    (q.mono (show j ≤ j+2 by omega) (Nat.le_refl _))
  exact ⟨_,(r.seq (l.seq st)).mono (by omega),
    (ft.trans fs).mono (Nat.le_refl _) (by omega),stored⟩

def Code.op (o : BinOp) : Code where
  stmt j := .assign j (.bin o (.load (.reg j)) (.load (off j 1)))
  det _ := trivial

theorem operation (op : BinOp) (le : op.eval u v < 2^w) :
    Computes w (Code.op op) (.pair (.atom u) (.atom v)) (.atom (op.eval u v)) 8 := by
  intro j pos s room val
  obtain ⟨bound,left,right⟩ := val
  change s.mem (s.regs j) = u at left
  change s.mem (s.regs j+1) = v at right
  have ev : (Expr.bin op (.load (.reg j)) (.load (off j 1))).eval w s = some (op.eval u v) := by
    have h := off_eval (w := w) (s := s) (j := j) (a := 1) (by omega)
    rw [Expr.eval,Expr.eval,Expr.eval,Expr.eval,h]
    simp only [Option.map_some,left,right,if_pos le]
  exact ⟨_,Run.assign j ev,(Frame.save s pos _).mono (Nat.le_refl _) (by decide),
    save_holds pos rfl⟩

def Code.branch (c d e : Code) : Code where
  stmt j := .seq (atReg j (j+1) c) (.cond (.reg (j+1)) (d.stmt j) (e.stmt j))
  det j := ⟨atReg_det _ _ _,d.det j,e.det j⟩

theorem Computes.branch (h : Computes w c x (.atom u) a)
    (g : Computes w (if u = 0 then e else d) x y b) :
    Computes w (c.branch d e) x y (a+b+6) := by
  intro j pos s room val
  obtain ⟨t,r,f,q⟩ := h.atReg (Nat.succ_pos j) (by omega) val
  obtain ⟨p,l,fr,out⟩ := g j pos t (by have := f.size;omega) (f.holds pos (Nat.lt_succ_self _) val)
  have ev : (Expr.reg (j+1)).eval w t = some u := congrArg some (show t.regs (j+1) = u from q)
  have choose : Run w (if u = 0 then e.stmt j else d.stmt j) t p b := by
    split <;> split at l <;> first | contradiction | exact l
  have step : Run w (.cond (.reg (j+1)) (d.stmt j) (e.stmt j)) t p (1+b+1) :=
    Run.cond ev choose
  exact ⟨_,(r.seq step).mono (by omega),
    ((f.mono (Nat.le_succ _) (Nat.le_refl _)).trans fr).mono (Nat.le_refl _) (by omega),out⟩

end KMST.RAM
