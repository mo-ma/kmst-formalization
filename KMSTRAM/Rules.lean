import KMSTRAM.Fast

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open WordRAM Bit
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x y z : ι → Data}
  {u v : ι → Nat}

theorem Fast.fst (h : Fast src x (fun i => .pair (y i) (z i))) : Fast src x y :=
  h.comp ⟨_,_,Poly.fixed 3,fun i w _ _ => left w (y i) (z i)⟩

theorem Fast.snd (h : Fast src x (fun i => .pair (y i) (z i))) : Fast src x z :=
  h.comp ⟨_,_,Poly.fixed 5,fun i w _ _ => right w (y i) (z i)⟩

theorem Fast.const (src : ι → List Nat) (x : ι → Data) (a : Nat) :
    Fast src x (fun _ => .atom a) := by
  refine ⟨Code.const a,_,Poly.fixed (a+2),?_⟩
  intro i w _ room
  exact (constant (x i) (a := a) (w := w) (by omega)).mono (by omega)

theorem Fast.fixed (src : ι → List Nat) (x : ι → Data) (a : Data) :
    Fast src x (fun _ => a) := by
  induction a with
  | atom a => exact Fast.const src x a
  | pair _ _ l r => exact l.pair r

theorem Fast.bin (a : Fast src x (fun i => .atom (u i)))
    (b : Fast src x (fun i => .atom (v i))) (o : BinOp)
    (cap : Bound src (fun i => o.eval (u i) (v i))) :
    Fast src x (fun i => .atom (o.eval (u i) (v i))) := by
  obtain ⟨p,hp,le⟩ := cap
  refine (a.pair b).comp ⟨Code.op o,_,hp.add (Poly.fixed 8),?_⟩
  intro i w _ room
  exact (operation o (w := w) (u := u i) (v := v i)
    (Nat.lt_of_le_of_lt (le i) (by omega))).mono (by omega)

theorem Fast.raw (a : Fast src x (fun i => .atom (u i)))
    (b : Fast src x (fun i => .atom (v i))) (o : BinOp)
    (cap : ∀ i, o.eval (u i) (v i) ≤ span (src i)) :
    Fast src x (fun i => .atom (o.eval (u i) (v i))) :=
  (a.pair b).comp ⟨Code.op o,_,Poly.fixed 8,fun i _ base _ =>
    operation o (Nat.lt_of_le_of_lt (cap i) base)⟩

theorem Fast.add (a : Fast src x (fun i => .atom (u i)))
    (b : Fast src x (fun i => .atom (v i))) (hu : Bound src u) (hv : Bound src v) :
    Fast src x (fun i => .atom (u i + v i)) := a.bin b .add (hu.add hv)

theorem Fast.succ (a : Fast src x (fun i => .atom (u i))) (hu : Bound src u) :
    Fast src x (fun i => .atom (u i + 1)) := a.add (Fast.const _ _ 1) hu (Bound.const _ 1)

theorem Fast.sub (a : Fast src x (fun i => .atom (u i)))
    (b : Fast src x (fun i => .atom (v i))) (hu : Bound src u) :
    Fast src x (fun i => .atom (u i - v i)) :=
  a.bin b .sub (hu.mono (fun _ => Nat.sub_le _ _))

theorem Fast.eq (a : Fast src x (fun i => .atom (u i)))
    (b : Fast src x (fun i => .atom (v i))) :
    Fast src x (fun i => .atom (if u i = v i then 1 else 0)) :=
  a.bin b .eq ((Bound.const _ 1).mono (by intro i;simp only [BinOp.eval];split <;> decide))

theorem Fast.lt (a : Fast src x (fun i => .atom (u i)))
    (b : Fast src x (fun i => .atom (v i))) :
    Fast src x (fun i => .atom (if u i < v i then 1 else 0)) :=
  a.bin b .lt ((Bound.const _ 1).mono (by intro i;simp only [BinOp.eval];split <;> decide))

theorem Fast.split (a : Fast src x (fun i => .atom (u i)))
    (pos : Fast (fun i : {j // u j ≠ 0} => src i.val) (fun i => x i.val) (fun i => y i.val))
    (zero : Fast (fun i : {j // u j = 0} => src i.val) (fun i => x i.val) (fun i => y i.val)) :
    Fast src x y := by
  obtain ⟨c,p,hp,run⟩ := a
  obtain ⟨d,q,hq,yes⟩ := pos
  obtain ⟨e,r,hr,no⟩ := zero
  refine ⟨c.branch d e,_,(hp.add (hq.add hr)).add (Poly.fixed 6),?_⟩
  intro i w base room
  refine (run i w base (by omega)).branch ?_
  split
  · next h => exact (no ⟨i,h⟩ w base (by dsimp;omega)).mono (by dsimp;omega)
  · next h => exact (yes ⟨i,h⟩ w base (by dsimp;omega)).mono (by dsimp;omega)

end KMST.RAM
