import KMSTRAM.GroupRun

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {G H : ι → Graph} {M : Nat} {us vs : ι → List Nat} {v r : ι → Nat}
  {a : ι → Tree} {es : ι → List Edge} {q : ι → KMST.Test.Scale}
  {E : ι → PrizeFlow.Set} {c : ι → PrizeFlow.Connection} {l : ι → PrizeFlow.Labels}

namespace ScaleRun
variable (h : ScaleRun src x G q M)
include h

theorem groupTree (data : Fast src x (fun j => groupData (E j)))
    (mem : ∀ j, E j ∈ Test.groups (q j) (G j)) :
    Fast src x (fun j => tree (Test.steiner (G j) (E j).seed (E j).nodes)) := by
  refine h.steiner data.fst (data.groupNodes h.space) (M := M+1) ?_
  intro j
  exact Nat.succ_le_succ (Nat.le_trans (Test.group_spec (mem j)).2 (h.limit j))

def checkGroup (q : Test.Scale) (G : Graph) (E : PrizeFlow.Set) :=
  decide (Test.admissible q E ∧
    (Test.steiner G E.seed E.nodes).cost ≤ explicit.alpha * total q.h E.rest)

theorem check (data : Fast src x (fun j => groupData (E j)))
    (mem : ∀ j, E j ∈ Test.groups (q j) (G j)) :
    Decides src x (fun j => checkGroup (q j) (G j) (E j)) := by
  have valid j := (Test.group_spec (mem j)).1
  have cost := (h.groupTree data mem).treeCost h.space
  have val := h.sum data.snd (fun j => (List.cons_subset.mp (valid j)).2)
  have le := Decides.priceLE cost ((Fraction.const _ _ explicit.alpha).mul val)
  exact ((h.admissible data valid).and le).congr (by simp [checkGroup])

theorem direct : Fast src x (fun j => optional connection (Test.directTest (q j) (G j))) := by
  let sol j := (Test.groups (q j) (G j)).find? (checkGroup (q j) (G j))
  have hit : Fast src x (fun j => optional groupData (sol j)) :=
    h.groups.find (h.groups.len h.space) (fun j => checkGroup (q j) (G j)) (by
      exact (h.each h.groups).check (Fast.id _ _).snd (item_mem _))
  let ix (m : Present sol) := m.val
  have arg := Fast.id (fun m : Present sol => src m.val)
    (fun m => .pair (x m.val) (groupData (payloadOf sol m)))
  have sub := h.reindex ix arg.fst (hit.present h.space)
  refine hit.optMap connection (fun j e => ⟨e,Test.steiner (G j) e.seed e.nodes⟩) ?_
  exact arg.snd.pair (sub.groupTree arg.snd
    (fun m => List.mem_of_find?_eq_some (payload_eq sol m)))

end ScaleRun

end KMST.RAM
