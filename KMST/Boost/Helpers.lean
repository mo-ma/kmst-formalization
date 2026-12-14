import KMST.Boost.Costs

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

variable {t' : Tree}

/-- Scaling of paid growth missing any subset. This statement refers
only to ordinary growth with two different per-vertex prices. -/
def Scaling (i : Input) (k : Nat) :=
  ∀ {j v}, Later i j v → ∀ vs, avoid j k vs ≤ (1+v)*avoid i k vs

theorem Opening.early (o : Opening i B k) (vs : List Nat) :
    left i k B vs ≤ a - collected i B vs := by
  have hit := early_hit o.valid vs
  have nz : unitCost B ≠ 0 := by have := o.unit;grind
  have eq : threshold B = a*unitCost B := rfl
  apply Rat.le_of_mul_le_mul_right _ o.unit
  unfold left collected funds
  rw [show ∀ a b c : Rat, (a-b)*c = a*c-b*c by intros;grind,
    Rat.div_mul_cancel nz,Rat.div_mul_cancel nz,avoid,o.paid,eq]
  grind

theorem Scaling.estimates (scale : Scaling i k) (h : Instance i B k O)
    (o : Opening i B k) : Estimates i B k := by
  refine ⟨?_,fun l tree => h.transport l tree⟩
  intro j v t l tree
  rw [(l.setup h.setup).parcels (l.builds tree)]
  have le := Rat.mul_le_mul_of_nonneg_left (o.early t.vertices)
    (show 0 ≤ 1+v by have := l.nn;grind)
  apply Rat.le_trans _ le
  unfold left
  apply Rat.le_of_mul_le_mul_right _ h.setup.unit
  have nz : unitCost B ≠ 0 := by have := o.unit;grind
  rw [Rat.mul_assoc (1+v),Rat.div_mul_cancel nz,Rat.div_mul_cancel nz]
  exact scale l _

theorem Over.paid (over : Over i j k B t) (h : Instance i B k O)
    (tree : Builds i.G t.vertices t.edges) :
    margin i B t + relative i j * missing i B O t.vertices < W (weight (reserve i B)) := by
  obtain ⟨P,Q,c⟩ := h.compare t.vertices
  have f := c.strong h over.later
  have bad := over.bad
  rw [(over.later.setup h.setup).parcels (over.later.builds tree)] at bad
  have := over.high
  have := c.early h
  have := (over.later.instanceAt h).delta_nn
  change collected i B t.vertices - bill B (pieces i B t) + _ < _
  grind

theorem Over.miss (over : Over i j k B t) (h : Instance i B k O)
    (e : Estimates i B k) (tree : Builds i.G t.vertices t.edges) (vs : List Nat) :
    Miss (collected i B vs) (missing i B O vs) (weight (reserve i B))
      (missed i B vs t) (margin i B t) := by
  obtain ⟨low,keep⟩ := (predict_coverage h vs t).2
  exact ⟨collected i B t.vertices,missing i B O t.vertices,relative i j,
    over.later.nn,h.setup.funds_nn _,low,keep,(e.violation tree over).gap.2,over.paid h tree⟩

theorem Repairs.failed (r : Repairs i B O vs t t') (h : Instance i B k O)
    (e : Estimates i B k) (c : Comparison i O vs P Q) (small : collected i B vs < a)
    (z : weight (reserve i B) < 18/1000) (lost : Lost i k B [t,t']) :
    FailedHelper (collected i B vs) (missing i B O vs) (slack i B O vs P) := by
  obtain ⟨j,over⟩ := lost t (by simp)
  obtain ⟨j',over'⟩ := lost t' (by simp)
  have range : Range (collected i B vs) (weight (reserve i B)) :=
    ⟨h.setup.funds_nn _,small,h.setup.weight_nn,z⟩
  exact failed_helper range rfl (h.setup.funds_nn _) (h.setup.funds_nn _) (c.early h)
    (r.benefit h c small) (over.miss h e r.first vs) (e.violation r.second over').gap.1

end KMST.Boost
