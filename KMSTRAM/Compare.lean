import KMSTRAM.Adder

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Carry
set_option autoImplicit false

theorem Carry.borrow (a b j : Nat) :
    a < b ↔ cut a j < cut b j + carry true a b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ih,carry,cut,cut]
    have h := Carry.small true a b j
    simp only [Carry.next,Carry.value,if_true]
    omega

theorem Carry.order (a b : Nat) : carry true a b (width a + width b) =
    if a < b then 1 else 0 := by
  have h := Carry.borrow a b (width a + width b)
  rw [cut_zero (Nat.le_add_right _ _),cut_zero (Nat.le_add_left _ _)] at h
  have := Carry.small true a b (width a + width b)
  split <;> omega

variable {ι : Type} {src : ι → List Nat} {x y : ι → Data}
  {a b : ι → Nat} {p : ι → Prop} [DecidablePred p]

theorem Fast.branches (flag : Fast src x (fun i => .atom (if p i then 1 else 0)))
    (yes : Fast (fun j : Subtype p => src j.val) (fun j => x j.val) (fun j => y j.val))
    (no : Fast (fun j : {i // ¬ p i} => src j.val) (fun j => x j.val) (fun j => y j.val)) :
    Fast src x y := by
  refine flag.split ?_ ?_
  · exact yes.pull (fun i : {j // (if p j then 1 else 0 : Nat) ≠ 0} => ⟨i.val,by have := i.property;grind⟩)
  · exact no.pull (fun i : {j // (if p j then 1 else 0 : Nat) = 0} => ⟨i.val,by intro h;have := i.property;simp [h] at this⟩)

theorem Fast.less (l : Fast src x (fun i => wide (a i)))
    (r : Fast src x (fun i => wide (b i)))
    (ca : Bound src (fun i => RAM.width (a i))) (cb : Bound src (fun i => RAM.width (b i))) :
    Fast src x (fun i => .atom (if a i < b i then 1 else 0)) := by
  let n (i : ι) := RAM.width (a i)+RAM.width (b i)
  have count := l.width.add r.width ca cb
  have final := count.loop (ca.add cb) (fun i k => state true (a i) (b i) k)
    (l.pair (r.pair (Fast.const _ _ 0)))
    (Fast.id (fun j : Steps n => src j.1) (fun j => state true (a j.1) (b j.1) j.2.val)).nextCol
  unfold state at final
  exact final.snd.snd.congr (by intro i;rw [Carry.order])

theorem Fast.diff (l : Fast src x (fun i => wide (a i)))
    (r : Fast src x (fun i => wide (b i)))
    (ca : Bound src (fun i => RAM.width (a i))) (cb : Bound src (fun i => RAM.width (b i))) :
    Fast src x (fun i => wide (a i-b i)) := by
  refine (l.less r ca cb).branches ?_ ?_
  · refine (Fast.fixed _ _ (wide 0)).congr ?_
    intro j
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt j.property)]
  let f (j : {i // ¬ a i < b i}) := j.val
  exact (l.pull f).minus (r.pull f) (ca.pull f) (cb.pull f)
    (fun j => Nat.le_of_not_lt j.property)

end KMST.RAM
