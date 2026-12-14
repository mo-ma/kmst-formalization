import KMSTRAM.Heap

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open WordRAM
set_option autoImplicit false

def off (j a : Nat) : Expr := .bin .add (.reg j) (.const a)

theorem off_eval {s : State} {w j a : Nat} (le : s.regs j + a < 2^w) :
    (off j a).eval w s = some (s.regs j + a) := by
  have ha : a < 2^w := by omega
  simp [off,Expr.eval,BinOp.eval,ha,le]

def pack (a b j : Nat) : Stmt :=
  .seq (.store (.reg 0) (.reg a))
    (.seq (.store (off 0 1) (.reg b))
      (.seq (.assign j (.reg 0)) (.assign 0 (off 0 2))))

theorem pack_det (a b j : Nat) : (pack a b j).NoRand := by simp [pack,Stmt.NoRand]

variable {s : State} {w j a b : Nat} {x y : Data}

theorem alloc (pos : 0 < j) (room : s.regs 0 + 2 < 2^w)
    (left : Holds s a x) (right : Holds s b y) :
    ∃ t, Run w (pack a b j) s t 17 ∧ Frame j s t 2 ∧ Holds t j (.pair x y) := by
  let p := s.regs 0
  let s₁ := setM s p (s.regs a)
  let s₂ := setM s₁ (p+1) (s.regs b)
  let s₃ := setR s₂ j p
  let t := setR s₃ 0 (p+2)
  have top : s₃.regs 0 = p := Function.update_of_ne (by omega : 0 ≠ j) _ _
  have r₁ : Run w (.store (.reg 0) (.reg a)) s s₁ 3 := Run.store rfl rfl
  have r₂ : Run w (.store (off 0 1) (.reg b)) s₁ s₂ 5 :=
    Run.store (off_eval (show s₁.regs 0+1 < 2^w from Nat.lt_trans (Nat.lt_succ_self _) room)) rfl
  have r₃ : Run w (.assign j (.reg 0)) s₂ s₃ 2 := Run.assign _ rfl
  have val : (off 0 2).eval w s₃ = some (p+2) := by
    rw [off_eval (by rw [top];exact room),top]
  have r₄ : Run w (.assign 0 (off 0 2)) s₃ t 4 := Run.assign _ val
  have endTop : t.regs 0 = p+2 := by simp [t,setR]
  have loc : t.regs j = p := by simp [t,s₃,setR,show j ≠ 0 by omega]
  have frame : Frame j s t 2 := by
    refine ⟨by rw [endTop];exact Nat.le_add_right _ _,Nat.le_of_eq endTop,?_,?_⟩
    · intro i lt
      change i < p at lt
      change s₂.mem i = _
      simp [s₂,s₁,setM,show i ≠ p by omega,show i ≠ p+1 by omega]
    intro i hi lt
    simp [t,s₃,s₂,s₁,setR,setM,show i ≠ 0 by omega,show i ≠ j by omega]
  refine ⟨t,r₁.seq (r₂.seq (r₃.seq r₄)),frame,?_⟩
  have ea : t.mem p = s.regs a := by
    change s₂.mem p = _
    simp [s₂,s₁,setM]
  have eb : t.mem (p+1) = s.regs b := by simp [t,s₃,s₂,setR,setM]
  rw [Holds,loc,Stores,endTop,ea,eb]
  exact ⟨Nat.lt_succ_self _,frame.keep left,frame.keep right⟩

def Code.left : Code := ⟨fun j => .assign j (.load (.reg j)),fun _ => trivial⟩
def Code.right : Code := ⟨fun j => .assign j (.load (off j 1)),fun _ => trivial⟩
def Code.const (v : Nat) : Code := ⟨fun j => .assign j (.const v),fun _ => trivial⟩

theorem save_holds {v : Nat} (pos : 0 < j) (h : Stores s v x) :
    Holds (setR s j v) j x := by
  rw [Holds,show (setR s j v).regs j = v from Function.update_self _ _ _]
  exact (Frame.save s pos v).keep h

theorem left (w : Nat) (x y : Data) : Computes w Code.left (.pair x y) x 3 := by
  intro j pos s _ val
  obtain ⟨_,a,_⟩ := val
  exact ⟨_,Run.assign j rfl,(Frame.save s pos _).mono (Nat.le_refl _) (by decide),
    save_holds pos a⟩

theorem right (w : Nat) (x y : Data) : Computes w Code.right (.pair x y) y 5 := by
  intro j pos s room val
  obtain ⟨bound,_,a⟩ := val
  have ev : (Expr.load (off j 1)).eval w s = some (s.mem (s.regs j+1)) := by
    rw [Expr.eval,off_eval (by omega)];rfl
  exact ⟨_,Run.assign j ev,(Frame.save s pos _).mono (Nat.le_refl _) (by decide),
    save_holds pos a⟩

theorem constant (x : Data) (h : a < 2^w) : Computes w (Code.const a) x (.atom a) 2 := by
  intro j pos s _ _
  have ev : (Expr.const a).eval w s = some a := by rw [Expr.eval,if_pos h]
  exact ⟨_,Run.assign j ev,(Frame.save s pos _).mono (Nat.le_refl _) (by decide),
    save_holds pos rfl⟩

end KMST.RAM
