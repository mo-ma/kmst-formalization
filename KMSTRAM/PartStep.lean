import KMSTRAM.PartTable

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {u : ι → Input} {B z q : ι → Rat} {b : ι → Bool} {r : ι → Search.Result}
  {a : ι → Tree} {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel}

open Second Purchase

variable {G : ι → Graph} {T : ι → Table} {es : ι → List Edge} {e : ι → Edge}
  {v : ι → Nat} {l : ι → List Part} {d f : ι → Part}

theorem Fast.partStep (tab : Fast src x (fun j => partsTable (n j) (T j))) (s : Space src x)
    (key : Fast src x (fun j => edge (e j))) (price : Fraction src x B)
    (ok : ∀ j, (e j).u < n j ∧ (e j).v < n j) :
    Fast src x (fun j => partsTable (n j) (updatePart (B j) (T j) (e j))) ∧
    Fast src x (fun j => row partData (releasePart (B j) (T j) (e j))) := by
  have l := tab.getPart s key.fst (fun j => (ok j).1)
  have r := tab.getPart s key.snd.fst (fun j => (ok j).2)
  have both := key.joinPart l r s
  have high := Decides.priceLE price (key.snd.snd.price s)
  have enough := Decides.priceLE price (both.partCost s)
  have restart := tab.storePart s key.fst key.fst.unitPart
  have keep := tab.storePart s key.fst both
  have first := Fast.single (e := partData) (a := fun j => T j (e j).v) r
  have last := Fast.single (e := partData) (a := fun j => merged (T j) (e j)) both
  refine ⟨(high.branch tab (enough.branch restart keep)).congr ?_,
    (high.branch first (enough.branch last (Fast.nil _ _ partData))).congr ?_⟩
  · intro j
    dsimp only [updatePart,merged]
    split
    · rfl
    · split <;> rfl
  · intro j
    dsimp only [releasePart,merged]
    split
    · rfl
    · split <;> rfl

def pending (h : Rat) (es : List Edge) (m : Nat) :=
  (es.take m).foldl (updatePart h) unitPart

theorem pending_next (h : Rat) (es : List Edge) {m : Nat} (ok : m < es.length) :
    pending h es (m+1) = updatePart h (pending h es m) es[m] := by
  rw [pending,List.take_add_one,List.getElem?_eq_getElem ok,List.foldl_append]
  rfl

theorem pending_ok {A : Graph} {us : List Nat} {ds : List Edge}
    (h : Builds A us ds) (price : Rat) (m : Nat) (le : m ≤ ds.length) :
    Inventory A ds.length (ds.drop m) (pending price ds m) := by
  induction m with
  | zero => simpa [pending] using Inventory.init h
  | succ m ih =>
    have head := ih (by omega)
    rw [← List.getElem_cons_drop le] at head
    rw [pending_next _ _ le]
    exact head.next _

theorem Fast.treeRoot (b : Fast src x (fun j => tree (a j))) (s : Space src x) :
    Fast src x (fun j => .atom (Purchase.root (a j).vertices)) := by
  have vs := b.fst.reverse (b.fst.len s)
  refine (vs.firstD (vs.len s)).congr ?_
  intro j
  simp [Purchase.root,List.headD_eq_head?_getD]

end KMST.RAM
