import KMSTRAM.Restore

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open WordRAM
set_option autoImplicit false

def cells : Data → Nat
  | .atom _ => 0
  | .pair x y => cells x + cells y + 2

theorem store_pair {s : State} {a b : Nat} {x y : Data} (l : Stores s a x)
    (r : Stores s b y) : ∃ t p, Frame 1 s t 2 ∧ Stores t p (.pair x y) := by
  let u := setR s 1 a
  let v := setR u 2 b
  have f : Frame 1 s u 0 := Frame.save s (by decide) a
  have g : Frame 2 u v 0 := Frame.save u (by decide) b
  have left : Holds v 1 x := g.holds (by decide) (by decide) (save_holds (by decide) l)
  have right : Holds v 2 y := save_holds (by decide) (f.keep r)
  obtain ⟨t,_,frame,out⟩ := alloc (j := 1) (by decide) Nat.lt_two_pow_self left right
  exact ⟨t,_,(f.trans (g.mono (by decide) (Nat.le_refl _))).trans frame,out⟩

theorem install (s : State) (x : Data) : ∃ t p, Frame 1 s t (cells x) ∧ Stores t p x := by
  induction x generalizing s with
  | atom a => exact ⟨s,a,Frame.refl _ _,rfl⟩
  | pair a b l r =>
    obtain ⟨v,p,f,x⟩ := l s
    obtain ⟨w,q,g,y⟩ := r v
    obtain ⟨t,k,j,z⟩ := store_pair (g.keep x) y
    exact ⟨t,k,(f.trans g).trans j,z⟩

variable {ι κ α : Type} {src : ι → List Nat} {x y : ι → Data}
  {xs : ι → List α} {e : α → Data} {a : ι → Nat} {f : ι → Rat}

def Foot (src : ι → List Nat) (x : ι → Data) := Bound src (fun i => cells (x i))

theorem Space.extend (h : Space src x) (g : Foot src y) :
    Space src (fun i => .pair (x i) (y i)) := by
  obtain ⟨p,hp,old⟩ := h
  obtain ⟨q,hq,le⟩ := g
  refine ⟨_,(hp.add hq).add (.fixed 2),?_⟩
  intro i
  obtain ⟨s,a,sz,val⟩ := old i
  obtain ⟨v,b,frame,got⟩ := install s (y i)
  obtain ⟨t,k,endFrame,out⟩ := store_pair (frame.keep val) got
  have size := (frame.trans endFrame).size
  have len : cells (y i) ≤ q (bits (src i)) := le i
  exact ⟨_,_,by omega,out⟩

theorem Foot.pair (h : Foot src x) (g : Foot src y) :
    Foot src (fun i => .pair (x i) (y i)) :=
  (Bound.add h g).add (Bound.const _ 2)

theorem Foot.atom (src : ι → List Nat) (a : ι → Nat) :
    Foot src (fun i => .atom (a i)) := Bound.const _ 0

theorem Foot.pull (h : Foot src x) (r : κ → ι) :
    Foot (fun i => src (r i)) (fun i => x (r i)) := Bound.pull h r

theorem row_size {l : List α} {k : Nat} (h : ∀ a ∈ l, cells (e a) ≤ k) :
    cells (row e l) ≤ (k+4)*l.length+2 := by
  induction l with
  | nil => simp [cells,row]
  | cons a l ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp h
    have := ih rest
    rw [row,cells,cells,cells,List.length_cons,Nat.mul_succ]
    omega

theorem Foot.list (cap : Bound src (fun i => (xs i).length))
    (children : Foot (fun j : Slots xs => src j.1) (fun j => e (item xs j))) :
    Foot src (fun i => row e (xs i)) := by
  obtain ⟨p,hp,le⟩ := children
  have sz : Bound src (fun i => p (bits (src i))) := ⟨p,hp,fun _ => Nat.le_refl _⟩
  apply (((sz.add (.const _ 4)).mul cap).add (.const _ 2)).mono
  intro i
  apply row_size
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem ha
  exact le ⟨i,⟨k,hk⟩⟩

theorem Foot.nats {ns : ι → List Nat} (cap : Bound src (fun i => (ns i).length)) :
    Foot src (fun i => row Data.atom (ns i)) := Foot.list cap (Foot.atom _ _)

theorem Foot.num (cap : Bound src (fun i => width (a i))) :
    Foot src (fun i => wide (a i)) :=
  Foot.nats (ns := fun i => binary (a i)) cap

theorem Foot.price (p : Precision src f) : Foot src (fun i => fraction (f i)) :=
  ((Foot.num (a := fun i => (f i).num.toNat) (p.num.smaller (by intro i;omega))).pair
    (Foot.num (a := fun i => (-(f i).num).toNat) (p.num.smaller (by intro i;omega)))).pair
    (Foot.num p.den)

end KMST.RAM
