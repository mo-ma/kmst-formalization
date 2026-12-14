import KMST.Boost.Weights

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

def priceOf (B : Rat) (t : Tree) := t.cost/unitCost B
def half (i : Input) (B : Rat) (vs : List Nat) (t : Tree) :=
  priceOf B t / 2 + missed i B vs t
def margin (i : Input) (B : Rat) (t : Tree) :=
  (quote i B t).credit - (quote i B t).bill

theorem Setup.link_cost (h : Setup i B k) (tree : Builds i.G t.vertices t.edges) :
    bill B (pieces i B t) ≤ (1+η)*priceOf B t/2 + η*η/2 := by
  have raw := (packages_spec tree h.short h.hpos).2.2.1.bill_bound
    parameters_valid.small.2.2.1
  rw [fee_eq] at raw
  change 2*total fee (pieces i B t) ≤ (1+η)*t.cost + η*(η*B) at raw
  have high : B ≤ unitCost B := by
    have := Rat.mul_pos (by decide +kernel : 0 < η) h.pos
    unfold unitCost;grind
  have eps := Rat.mul_le_mul_of_nonneg_left high (by decide +kernel : 0 ≤ η*η)
  have nz : unitCost B ≠ 0 := by have := h.unit;grind
  apply Rat.le_of_mul_le_mul_right _ h.unit
  unfold bill priceOf
  have eq : t.cost/unitCost B*unitCost B = t.cost := Rat.div_mul_cancel nz
  rw [Rat.div_mul_cancel nz]
  rw [show ∀ c d e f : Rat, (c*d/2+e/2)*f = (c*(d*f)+e*f)/2 by intros;grind,eq]
  grind

theorem Comparison.cost_le (c : Comparison i O vs P Q) (h : Instance i B k O) :
    total Edge.weight P/unitCost B ≤ 1 := by
  have split : O.cost = total Edge.weight P + total Edge.weight Q :=
    (total_perm Edge.weight c.divided).trans (total_append _ _ _)
  have nn : 0 ≤ total Edge.weight Q := total_nonneg (fun e _ => e.nonneg)
  have high : O.cost ≤ unitCost B := h.guess.above
  apply Rat.le_of_mul_le_mul_right _ h.setup.unit
  rw [Rat.div_mul_cancel (by have := h.setup.unit;grind)]
  grind

theorem Instance.missing_le (h : Instance i B k O) (vs : List Nat) :
    missing i B O vs ≤ collected i B vs := by
  rw [h.missing_eq]
  exact collected_le h.setup List.filter_sublist.subset

theorem Setup.half_nn (h : Setup i B k) (vs : List Nat) (t : Tree) :
    0 ≤ half i B vs t := by
  have pos : 0 ≤ priceOf B t := div_nn h.unit t.nonneg
  have := show 0 ≤ missed i B vs t from h.funds_nn _
  unfold half;grind

theorem Instance.margin (h : Instance i B k O) (tree : Builds i.G t.vertices t.edges)
    (small : half i B vs t ≤ 9) :
    collected i B vs - half i B vs t - e₀ ≤ Boost.margin i B t := by
  have := (predict_coverage h vs t).1
  have := h.setup.link_cost tree
  have xp : 0 ≤ missed i B vs t := h.setup.funds_nn _
  change _ ≤ collected i B t.vertices - bill B (pieces i B t)
  unfold half e₀ η at *
  grind

variable {t' : Tree}

structure Repairs (i : Input) (B : Rat) (O : Tree) (vs : List Nat) (t t' : Tree) : Prop where
  first : Builds i.G t.vertices t.edges
  second : Builds i.G t'.vertices t'.edges
  estimate : ∀ {P Q}, Comparison i O vs P Q →
    Prediction (total Edge.weight P/unitCost B) (missing i B O vs)
      (half i B vs t) (half i B vs t') (missed i B vs t)

theorem Repairs.benefit (r : Repairs i B O vs t t') (h : Instance i B k O)
    (c : Comparison i O vs P Q) (small : collected i B vs < a) :
    Benefit (collected i B vs) (missing i B O vs) (slack i B O vs P) (reserve i B)
      (missed i B vs t) (margin i B t) (margin i B t') := by
  have pred := r.estimate c
  have eq : total Edge.weight P/unitCost B =
      collected i B vs + 2*reserve i B + slack i B O vs P - missing i B O vs := by
    unfold slack;grind
  have size := c.cost_le h
  have bound := pred.estimate
  have := h.missing_le vs
  have := h.setup.half_nn vs t
  have := h.setup.half_nn vs t'
  have xp : 0 ≤ missed i B vs t := h.setup.funds_nn _
  unfold σ at bound
  unfold a d at small
  rw [eq] at pred
  exact pred.benefit (h.margin r.first (by grind)) (h.margin r.second (by grind))

end KMST.Boost
