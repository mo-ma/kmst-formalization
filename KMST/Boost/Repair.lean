import KMST.Boost.Helpers

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

abbrev Repair := Input → List Nat → Tree × Tree

def predict (repair : Repair) : Predict := fun i j _ t =>
  let A := repair i t.vertices
  let C := repair i (minimize i j t.vertices)
  [A.1,A.2,C.1,C.2]

def SolvesPrediction (i : Input) (B : Rat) (O : Tree) (repair : Repair) :=
  ∀ vs, vs ⊆ i.vertices → collected i B vs < a → weight (reserve i B) < 18/1000 →
    Repairs i B O vs (repair i vs).1 (repair i vs).2

theorem prediction_spec {repair : Repair} (h : Instance i B k O) (o : Opening i B k)
    (e : Estimates i B k) (r : SolvesPrediction i B O repair) :
    PredictionSpec i B k (predict repair) := by
  intro j v t l tree eligible
  let I := t.vertices
  let J := minimize i j I
  let A := repair i I
  let C := repair i J
  have inc : I ⊆ i.vertices := fun w hw => List.mem_range.mpr (tree.valid w hw)
  have small : collected i B I < a := eligible.jhi
  have m : Minimum i j B v k I J := minimum o l I
  have small' : collected i B J < a := by have := collected_le h.setup m.sub;grind
  have one : Repairs i B O I A.1 A.2 := r I inc small eligible.zhi
  have two : Repairs i B O J C.1 C.2 := r J (List.Subset.trans m.sub inc) small' eligible.zhi
  constructor
  · exact List.forall_mem_cons.mpr ⟨one.first,List.forall_mem_cons.mpr ⟨one.second,
      List.forall_mem_cons.mpr ⟨two.first,List.forall_mem_cons.mpr ⟨two.second,by simp⟩⟩⟩⟩
  · intro failed
    obtain ⟨P,Q,c⟩ := h.compare I
    obtain ⟨P',Q',c'⟩ := h.compare J
    have lost : Lost i k B ([A.1,A.2]++[C.1,C.2]) := failed
    have left := one.failed h e c small eligible.zhi
      (fun y hy => lost y (List.mem_append_left _ hy))
    have right := two.failed h e c' small' eligible.zhi
      (fun y hy => lost y (List.mem_append_right _ hy))
    have enough := (m.deletion h l c c').filter_bound left right
    unfold filtered
    rw [show (quote i B t).data = t from rfl]
    rw [(l.setup h.setup).parcels (l.builds tree)]
    change Boost.left j k B I ≤ _ - collected i B I - rate v*N (collected i B I)
    grind

end KMST.Boost
