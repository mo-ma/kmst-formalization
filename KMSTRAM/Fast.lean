import KMSTRAM.Compile

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A family of computations has one program and one polynomial for
all its indices. Indices are proof parameters only. The original input
controls the cost and the width available for an unmodified input word. -/
namespace KMST.RAM
open WordRAM Bit
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y z : ι → Data}
  {u v : ι → Nat}

def Bound (src : ι → List Nat) (f : ι → Nat) :=
  ∃ p, Poly p ∧ ∀ i, f i ≤ p (bits (src i))

def Fast (src : ι → List Nat) (x y : ι → Data) :=
  ∃ (c : Code) (p : Nat → Nat), Poly p ∧ ∀ i w, FitsBase w (src i) →
    p (bits (src i)) < 2^w → Computes w c (x i) (y i) (p (bits (src i)))

theorem Bound.const (src : ι → List Nat) (a : Nat) : Bound src (fun _ => a) :=
  ⟨_,Poly.fixed a,fun _ => Nat.le_refl _⟩

theorem Bound.input (src : ι → List Nat) : Bound src (fun i => bits (src i)) :=
  ⟨_,Poly.input,fun _ => Nat.le_refl _⟩

theorem Bound.mono (h : Bound src u) (g : ∀ i, v i ≤ u i) : Bound src v := by
  obtain ⟨p,hp,le⟩ := h
  exact ⟨p,hp,fun i => Nat.le_trans (g i) (le i)⟩

theorem Bound.add (h : Bound src u) (g : Bound src v) : Bound src (fun i => u i + v i) := by
  obtain ⟨p,hp,le⟩ := h
  obtain ⟨q,hq,lt⟩ := g
  exact ⟨_,hp.add hq,fun i => Nat.add_le_add (le i) (lt i)⟩

theorem Bound.mul (h : Bound src u) (g : Bound src v) : Bound src (fun i => u i * v i) := by
  obtain ⟨p,hp,le⟩ := h
  obtain ⟨q,hq,lt⟩ := g
  exact ⟨_,hp.mul hq,fun i => Nat.mul_le_mul (le i) (lt i)⟩

theorem Bound.pull (h : Bound src u) (f : κ → ι) :
    Bound (fun i => src (f i)) (fun i => u (f i)) := by
  obtain ⟨p,hp,le⟩ := h
  exact ⟨p,hp,fun i => le (f i)⟩

theorem Fast.pull (h : Fast src x y) (f : κ → ι) :
    Fast (fun i => src (f i)) (fun i => x (f i)) (fun i => y (f i)) := by
  obtain ⟨c,p,hp,run⟩ := h
  exact ⟨c,p,hp,fun i => run (f i)⟩

theorem Fast.congr (h : Fast src x y) (e : ∀ i, y i = z i) : Fast src x z := funext e ▸ h

theorem Fast.id (src : ι → List Nat) (x : ι → Data) : Fast src x x :=
  ⟨_,_,Poly.fixed 1,fun i w _ _ => pass w (x i)⟩

theorem Fast.comp (h : Fast src x y) (g : Fast src y z) : Fast src x z := by
  obtain ⟨c,p,hp,run⟩ := h
  obtain ⟨d,q,hq,go⟩ := g
  refine ⟨c.comp d,_,(hp.add hq).add (Poly.fixed 1),?_⟩
  intro i w base room
  exact (run i w base (by omega)).comp (go i w base (by omega))

theorem Fast.pair (h : Fast src x y) (g : Fast src x z) :
    Fast src x (fun i => .pair (y i) (z i)) := by
  obtain ⟨c,p,hp,run⟩ := h
  obtain ⟨d,q,hq,go⟩ := g
  refine ⟨c.both d,_,(hp.add hq).add (Poly.fixed 25),?_⟩
  intro i w base room
  exact (run i w base (by omega)).both (go i w base (by omega))

end KMST.RAM
