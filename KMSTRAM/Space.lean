import KMSTRAM.Option
import KMSTRAM.Bridge

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A polynomial-time computation on a polynomial heap produces a
polynomial heap. Each suffix of an encoded list stores its own length,
which forces at least one distinct memory location per suffix. -/
namespace KMST.RAM
open Bit WordRAM
set_option autoImplicit false

def Space {ι : Type} (src : ι → List Nat) (x : ι → Data) :=
  ∃ p, Poly p ∧ ∀ i, ∃ (s : State) (j : Nat), s.regs 0 ≤ p (bits (src i)) ∧ Stores s j (x i)

variable {ι κ α : Type} {src : ι → List Nat} {x y z : ι → Data}
  {e : α → Data} {xs : ι → List α} {v : ι → Option α}

theorem Space.pull (h : Space src x) (f : κ → ι) :
    Space (fun j => src (f j)) (fun j => x (f j)) := by
  obtain ⟨p,hp,go⟩ := h
  exact ⟨p,hp,fun j => go (f j)⟩

theorem Space.reach (h : Space src x) (f : ∀ i (s : State) a, Stores s a (x i) →
    ∃ b, Stores s b (y i)) : Space src y := by
  obtain ⟨p,hp,go⟩ := h
  refine ⟨p,hp,?_⟩
  intro i
  obtain ⟨s,a,le,val⟩ := go i
  obtain ⟨b,r⟩ := f i s a val
  exact ⟨s,b,le,r⟩

theorem Space.fst (h : Space src (fun i => .pair (x i) (y i))) : Space src x :=
  h.reach (fun _ _ _ s => ⟨_,s.2.1⟩)

theorem Space.snd (h : Space src (fun i => .pair (x i) (y i))) : Space src y :=
  h.reach (fun _ _ _ s => ⟨_,s.2.2⟩)

theorem Space.words (src : ι → List Nat) : Space src (fun i => RAM.words (src i)) := by
  refine ⟨_,((Poly.fixed 5).mul Poly.input).add (Poly.fixed 2),?_⟩
  intro i
  obtain ⟨s,_,sz,out⟩ := read_run (src i) Nat.lt_two_pow_self
  exact ⟨s,_,by have := length_le_bits (src i);omega,out⟩

theorem Fast.space (h : Fast src x y) (input : Space src x) : Space src y := by
  obtain ⟨p,hp,store⟩ := input
  obtain ⟨c,q,hq,run⟩ := h
  refine ⟨_,hp.add hq,?_⟩
  intro i
  obtain ⟨s,a,sz,val⟩ := store i
  let w := span (src i) + s.regs 0 + q (bits (src i))
  have bound : w < 2^w := Nat.lt_two_pow_self
  have base : FitsBase w (src i) := by unfold FitsBase;omega
  let r := setR s 2 a
  have top : r.regs 0 = s.regs 0 := by simp [r,setR]
  obtain ⟨t,_,frame,out⟩ := run i w base (by omega) 2 (by decide) r (by omega)
    (save_holds (by decide) val)
  exact ⟨t,_,by have := frame.size;omega,out⟩

theorem suffix_addresses {s : State} {a : Nat} {l : List α} (h : Stores s a (row e l)) :
    List.range l.length ⊆ (List.range (s.regs 0)).map s.mem := by
  intro k hk
  have lt := List.mem_range.mp hk
  clear hk
  induction l generalizing a with
  | nil => simp at lt
  | cons b l ih =>
    rw [row,Stores,Stores] at h
    obtain ⟨_,_,_,_,tail⟩ := h
    by_cases low : k < l.length
    · exact ih tail low
    have eq : k = l.length := by rw [List.length_cons] at lt;omega
    have shape : ∃ u, row e l = .pair (.atom l.length) u := by cases l <;> exact ⟨_,rfl⟩
    obtain ⟨u,hu⟩ := shape
    rw [hu,Stores] at tail
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_trans (Nat.lt_succ_self _) tail.1),
      (show s.mem _ = l.length from tail.2.1).trans eq.symm⟩

theorem Space.length (h : Space src (fun i => row e (xs i))) :
    Bound src (fun i => (xs i).length) := by
  obtain ⟨p,hp,store⟩ := h
  refine ⟨p,hp,?_⟩
  intro i
  obtain ⟨s,a,sz,val⟩ := store i
  have count := length_subset List.nodup_range (suffix_addresses val)
  rw [List.length_range,List.length_map,List.length_range] at count
  exact Nat.le_trans count sz

theorem stored_member {s : State} {a : Nat} {l : List α} {v : α}
    (h : Stores s a (row e l)) (hv : v ∈ l) : ∃ b, Stores s b (e v) := by
  induction l generalizing a with
  | nil => contradiction
  | cons b l ih =>
    rw [row,Stores,Stores] at h
    rcases List.mem_cons.mp hv with rfl|mem
    · exact ⟨_,h.2.2.2.1⟩
    exact ih h.2.2.2.2 mem

theorem Fast.slots (h : Fast src x (fun i => row e (xs i))) (input : Space src x) :
    Space (fun j : Slots xs => src j.1) (fun j => .pair (x j.1) (e (item xs j))) := by
  let d (p : Data × α) := Data.pair p.1 (e p.2)
  have all := h.map (h.space input).length d (fun i a => (x i,a)) (Fast.id _ _)
  have mem := (all.space input).pull (fun j : Slots xs => j.1)
  refine mem.reach ?_
  intro j s a val
  exact stored_member (v := (x j.1,item xs j)) val (List.mem_map.mpr ⟨_,item_mem xs j,rfl⟩)

theorem Fast.present (h : Fast src x (fun i => optional e (v i))) (input : Space src x) :
    Space (fun j : Present v => src j.val) (fun j => .pair (x j.val) (e (payloadOf v j))) := by
  let ix (j : Present v) := j.val
  have arg := (h.pull ix).get (fun j => j.property)
  exact ((Fast.id _ _).pair arg).space (input.pull ix)

theorem Space.magnitude {a : ι → Nat} (h : Space src (fun i => wide (a i))) :
    Bound src (fun i => width (a i)) := by
  unfold wide at h;exact h.length

end KMST.RAM
