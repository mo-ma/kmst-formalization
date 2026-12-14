import KMSTRAM.Transition

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {B : ι → Rat} {o : ι → First.Outcome}

open First

def sweepData : Sweep → Data
  | .answer t => .pair (.atom 0) (tree t)
  | .purchase z l => .pair (.atom 1) (.pair (fraction z) (fraction l))

def outcomeTag : Outcome → Nat
  | .direct _ => 0
  | .buy .. => 1
  | .transition .. => 2

def triple : Outcome → Rat × Rat × Rat
  | .transition z l b => (z,l,b)
  | _ => (0,0,0)

theorem transition_case {a : Outcome} (h : outcomeTag a = 2) :
    a = .transition (triple a).1 (triple a).2.1 (triple a).2.2 := by
  cases a <;> simp_all [outcomeTag,triple]

theorem Problem.finish (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (a : Fraction src x B) (quota : Counter src x k)
    (branch : Fast src x (fun j => outcome (o j))) :
    Fast src x (fun j => sweepData (First.finish (i j) (B j) (k j) (o j))) := by
  let rest (b : Outcome) := match outcome b with | .pair _ y => y | _ => Data.atom 0
  have tag := branch.congr (z := fun j => .pair (.atom (outcomeTag (o j))) (rest (o j)))
    (by intro j;dsimp only;cases o j <;> rfl)
  have test := Decides.eq tag.fst (Fast.const _ _ 2)
  refine test.casesOn ?_ ?_
  · let ix (m : {j // outcomeTag (o j) = 2}) := m.val
    let nums j := triple (o j)
    have vals := (tag.snd.pull ix).congr (z := fun m => .pair (fraction (nums m.val).1)
      (.pair (fraction (nums m.val).2.1) (fraction (nums m.val).2.2))) (by
        intro m
        conv => lhs;unfold ix;rw [transition_case m.property]
        rfl)
    have sub := h.pull ix
    have line := a.priceLine.pull ix
    have z := sub.point line (vals.fst.price sub.space)
    have l := sub.point line (vals.snd.fst.price sub.space)
    have b := sub.point line (vals.snd.snd.price sub.space)
    have answer := z.transition l b (fun _ => rfl) (fun _ => rfl)
      (fun m => valid m.val) (quota.pull ix)
    refine ((Fast.const _ _ 0).pair (answer.orderTree sub.data.snd.fst sub.space)).congr ?_
    intro m
    conv => rhs;rw [transition_case m.property]
    rfl
  · refine (branch.pull (fun m : {j // ¬outcomeTag (o j) = 2} => m.val)).congr ?_
    intro m
    have no := m.property
    cases eq : o m.val <;> first | rfl | (rw [eq] at no;contradiction)

theorem Problem.sweep (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (a : Fraction src x B) (quota : Counter src x k) :
    Fast src x (fun j => sweepData (First.sweep (i j) (B j) (k j))) :=
  h.finish valid a quota (h.search valid a quota)

theorem Instance.first_sweep :
    Fast raw env (fun j => sweepData (First.sweep (base j) (price j) (goal j))) :=
  prepared.sweep fixed_valid price_fast quota_run

end KMST.RAM
