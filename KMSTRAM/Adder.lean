import KMSTRAM.Carry

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Carry
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {a b z j : ι → Nat} {subFlag : Bool}

theorem Fast.mod2 (h : Fast src x (fun i => .atom (a i))) :
    Fast src x (fun i => .atom (a i%2)) :=
  h.bin (Fast.const _ _ 2) .mod ((Bound.const _ 2).mono
    (fun _ => Nat.le_of_lt (Nat.mod_lt _ (show 0 < 2 by decide))))

theorem Fast.div2 (h : Fast src x (fun i => .atom (a i))) (cap : Bound src a) :
    Fast src x (fun i => .atom (a i/2)) :=
  h.bin (Fast.const _ _ 2) .div (cap.mono (fun _ => Nat.div_le_self _ _))

theorem Carry.small (s : Bool) (a b j : Nat) : carry s a b j < 2 := by
  induction j with
  | zero => rw [carry];decide
  | succ j ih => rw [carry];cases s <;> simp [Carry.next,Carry.value] <;> omega

theorem Carry.bound (s : Bool) (a b j : Nat) : Carry.column s a b j < 4 := by
  have := Carry.small s a b j
  cases s <;> simp [Carry.column,Carry.value] <;> omega

theorem Fast.column (h : Fast src x (fun i => state subFlag (a i) (b i) (j i))) :
    Fast src x (fun i => .atom (Carry.column subFlag (a i) (b i) (j i))) := by
  unfold state at h
  have low := h.fst.halfLow.fst
  have other := h.snd.fst.halfLow.fst
  have two := Bound.const src 2
  have m : Bound src (fun i => cut (a i) (j i)%2) := two.mono (by intro i;omega)
  have n : Bound src (fun i => cut (b i) (j i)%2) := two.mono (by intro i;omega)
  have c : Bound src (fun i => carry subFlag (a i) (b i) (j i)) :=
    two.mono (fun i => Nat.le_of_lt (Carry.small _ _ _ _))
  have bc := other.add h.snd.snd n c
  cases subFlag
  · exact low.add bc m (n.add c)
  · exact ((Fast.const _ _ 2).add low two m).sub bc (two.add m)

theorem Fast.nextCol (h : Fast src x (fun i => state subFlag (a i) (b i) (j i))) :
    Fast src x (fun i => state subFlag (a i) (b i) (j i+1)) := by
  have small : Bound src (fun i => Carry.column subFlag (a i) (b i) (j i)) :=
    (Bound.const src 4).mono (fun _ => Nat.le_of_lt (Carry.bound _ _ _ _))
  have upper := h.column.div2 small
  unfold state at h
  refine h.fst.halfLow.snd.pair (h.snd.fst.halfLow.snd.pair ?_)
  cases subFlag
  · exact upper
  · exact (Fast.const _ _ 1).sub upper (Bound.const _ 1)

theorem Fast.arithmetic (l : Fast src x (fun i => wide (a i)))
    (r : Fast src x (fun i => wide (b i)))
    (ca : Bound src (fun i => RAM.width (a i))) (cb : Bound src (fun i => RAM.width (b i)))
    (rel : ∀ i, Rel subFlag (a i) (b i) (z i) 0) :
    Fast src x (fun i => wide (z i)) := by
  let n (i : ι) := RAM.width (a i)+RAM.width (b i)+1
  have count : Fast src x (fun i => .atom (n i)) :=
    (l.width.add r.width ca cb).succ (ca.add cb)
  have cap : Bound src n := (ca.add cb).add (Bound.const _ 1)
  let s (i : ι) (k : Nat) := state subFlag (a i) (b i) k
  let t (i : ι) (k : Nat) := wide (cut (z i) k)
  refine count.recurse cap s t (l.pair (r.pair (Fast.const _ _ 0))) ?_ ?_ ?_
  · have step := Fast.id (fun j : Steps n => src j.1) (fun j => state subFlag
      (a j.1) (b j.1) j.2.val)
    exact step.nextCol
  · refine (Fast.fixed _ _ (wide 0)).congr ?_
    intro i
    unfold t n
    rw [endCol (rel i)]
  · have same := Fast.id (fun j : Steps n => src j.1) (fun j => Data.pair
      (state subFlag (a j.1) (b j.1) j.2.val) (wide (cut (z j.1) (j.2.val+1))))
    have bit := same.fst.column.mod2
    have top : Bound (fun j : Steps n => src j.1)
        (fun j => RAM.width (cut (z j.1) (j.2.val+1))) := by
      refine (cap.pull (fun j : Steps n => j.1)).mono ?_
      intro j
      have h := rel j.1
      have le : z j.1 ≤ a j.1 + b j.1 := by cases subFlag <;> simp [Rel] at h <;> omega
      exact Nat.le_trans (width_mono (Nat.le_trans (cut_le _ _) le)) (width_add _ _)
    refine (same.snd.push bit top (fun _ => Nat.mod_lt _ (by decide))).congr ?_
    intro j
    exact congrArg wide (Carry.advance (rel j.1) _).symm

theorem Fast.plus (l : Fast src x (fun i => wide (a i)))
    (r : Fast src x (fun i => wide (b i)))
    (ca : Bound src (fun i => RAM.width (a i))) (cb : Bound src (fun i => RAM.width (b i))) :
    Fast src x (fun i => wide (a i+b i)) :=
  l.arithmetic (subFlag := false) r ca cb (fun _ => rfl)

theorem Fast.minus (l : Fast src x (fun i => wide (a i)))
    (r : Fast src x (fun i => wide (b i)))
    (ca : Bound src (fun i => RAM.width (a i))) (cb : Bound src (fun i => RAM.width (b i)))
    (le : ∀ i, b i ≤ a i) :
    Fast src x (fun i => wide (a i-b i)) :=
  l.arithmetic (subFlag := true) r ca cb (fun i => by simp [Rel,Nat.sub_add_cancel (le i)])

end KMST.RAM
