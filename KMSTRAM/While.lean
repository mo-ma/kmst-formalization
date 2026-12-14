import KMSTRAM.Rules

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A data-dependent loop, for example scanning the bits of an input
word. A decreasing bound is needed in the proof only. -/
namespace KMST.RAM
open WordRAM Bit
set_option autoImplicit false

def Code.untilZero (c : Code) : Code where
  stmt j := .loop (.load (.reg j)) (c.stmt j)
  det j := c.det j

variable {w b k : Nat} {c : Code} {u v : Nat} {x y z : Data}

theorem stop (c : Code) (w : Nat) (x : Data) :
    Computes w c.untilZero (.pair (.atom 0) x) (.pair (.atom 0) x) 3 := by
  intro j _ s _ input
  have ev : (Expr.load (.reg j)).eval w s = some 0 :=
    congrArg some (show s.mem (s.regs j) = 0 from input.2.1)
  exact ⟨s,Run.done _ ev,(Frame.refl j s).mono (Nat.le_refl _) (by decide),input⟩

theorem unroll (nz : u ≠ 0) (h : Computes w c (.pair (.atom u) x) y b)
    (g : Computes w c.untilZero y z k) :
    Computes w c.untilZero (.pair (.atom u) x) z (b+k+3) := by
  intro j pos s room input
  have ev : (Expr.load (.reg j)).eval w s = some u :=
    congrArg some (show s.mem (s.regs j) = u from input.2.1)
  obtain ⟨t,r,f,val⟩ := h j pos s (by omega) input
  obtain ⟨p,l,m,out⟩ := g j pos t (by have := f.size;omega) val
  have cost : Run w (c.untilZero.stmt j) s p (2+b+k+1) := Run.more ev nz r l
  exact ⟨_,cost.mono (by omega),(f.trans m).mono (Nat.le_refl _) (by omega),out⟩

variable {ι : Type} {src : ι → List Nat}

theorem Fast.untilZero (test : ι → Nat) (payload result : ι → Data)
    (rank : ι → Nat) (bound : Bound src rank)
    (endCase : ∀ i, test i = 0 → payload i = result i)
    (next : {i // test i ≠ 0} → ι)
    (stable : ∀ i, src (next i) = src i.val)
    (invar : ∀ i, result (next i) = result i.val)
    (decr : ∀ i, rank (next i) < rank i.val)
    (step : Fast (fun i : {j // test j ≠ 0} => src i.val)
      (fun i => .pair (.atom (test i.val)) (payload i.val))
      (fun i => .pair (.atom (test (next i))) (payload (next i)))) :
    Fast src (fun i => .pair (.atom (test i)) (payload i)) result := by
  obtain ⟨code,p,hp,go⟩ := step
  obtain ⟨q,hq,le⟩ := bound
  have all (n w : Nat) (room : p n < 2^w) (d : Nat) (i : ι) (fits : FitsBase w (src i))
      (eq : bits (src i) = n) (cap : rank i ≤ d) :
      Computes w code.untilZero (.pair (.atom (test i)) (payload i))
        (.pair (.atom 0) (result i)) ((p n+3)*d+3) := by
    induction d generalizing i with
    | zero =>
      have hz : test i = 0 := by
        by_cases h : test i = 0
        · exact h
        have lt : rank (next ⟨i,h⟩) < rank i := decr _
        omega
      rw [endCase i hz,hz,Nat.mul_zero]
      exact stop _ _ _
    | succ d ih =>
      by_cases h : test i = 0
      · rw [endCase i h,h];exact (stop _ _ _).mono (by omega)
      let j : {j // test j ≠ 0} := ⟨i,h⟩
      have same : src (next j) = src i := stable j
      have lt : rank (next j) < rank i := decr _
      have first := go j w fits (by change p (bits (src i)) < _;rw [eq];exact room)
      change Computes w code (.pair (.atom (test i)) (payload i))
        (.pair (.atom (test (next j))) (payload (next j))) (p (bits (src i))) at first
      rw [eq] at first
      have rest := ih (next j) (by rw [same];exact fits) (by rw [same];exact eq) (by omega)
      rw [invar j] at rest
      rw [Nat.mul_succ]
      exact (unroll h first rest).mono (by omega)
  apply Fast.snd (y := fun _ => .atom 0)
  refine ⟨code.untilZero,_,((((hp.add (.fixed 3)).mul hq).add (.fixed 3)).add hp),?_⟩
  intro i w base room
  exact (all (bits (src i)) w (by omega) _ i base rfl (le i)).mono (by omega)

end KMST.RAM
