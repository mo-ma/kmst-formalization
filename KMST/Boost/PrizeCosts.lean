import KMST.Boost.Repair

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

def prizeRate (u : Rat) := (1+u)/(1+η)

theorem div_mono {m n D : Rat} (pos : 0 < D) (le : m ≤ n) : m/D ≤ n/D := by
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (by grind),Rat.div_mul_cancel (by grind)]
  exact le

theorem Opening.enough (o : Opening i B k) (h : Instance i B k O) :
    a ≤ funds i B O.vertices := by
  have raw : First.value i k ≤ mass (run i).trace (assigned i O.vertices) :=
    ((run_spec i).1.dual.lower_bound h.ready.optimal.1 h.ready.fixed).1
  apply Rat.le_of_mul_le_mul_right _ o.unit
  rw [funds,Rat.div_mul_cancel (by have := o.unit;grind)]
  rw [o.paid] at raw
  exact raw

theorem Setup.collect (h : Setup i B k) (vs : List Nat) :
    funds i B vs ≤ collected i B vs + reserve i B := by
  have raw : mass (run i).trace (assigned i vs) ≤
      mass (run i).trace (assigned i (outside i vs)) +
      mass (run i).trace (assigned i i.fixed) := by
    apply mass_subadd (run_spec i).1.dual.positive
    intro x _ y
    obtain ⟨nr,mem⟩ := Bool.and_eq_true_iff.mp y
    by_cases fixed : x.1.owner ∈ i.fixed
    · exact .inr (Bool.and_eq_true_iff.mpr ⟨nr,decide_eq_true fixed⟩)
    · exact .inl (Bool.and_eq_true_iff.mpr ⟨nr,decide_eq_true
        (List.mem_filter.mpr ⟨of_decide_eq_true mem,decide_eq_true fixed⟩)⟩)
  have nz : unitCost B ≠ 0 := by have := h.unit;grind
  apply Rat.le_of_mul_le_mul_right _ h.unit
  unfold collected reserve funds
  rw [Rat.add_mul,Rat.div_mul_cancel nz,Rat.div_mul_cancel nz,Rat.div_mul_cancel nz]
  exact raw

theorem prize_scaled {u C cost val opt D r : Rat} (pos : 0 < D)
    (raw : cost ≤ 2 * (prizeRate u*val - prizeRate u*opt + (1-r)*C)) :
    cost/D/2 ≤ (1+u)*(val/D-opt/D)/(1+η)+(1-r)*(C/D) := by
  have nz : D ≠ 0 := by grind
  have eq : (1+u)*(val/D-opt/D)/(1+η) = prizeRate u*(val/D-opt/D) := by
    unfold prizeRate
    rw [Rat.div_def,Rat.div_def];grind
  rw [eq]
  apply Rat.le_of_mul_le_mul_right _ pos
  have sub (x y : Rat) : (x-y)*D = x*D-y*D := by grind
  have half (x : Rat) : x/2*D = x*D/2 := by grind
  rw [half,Rat.add_mul,Rat.mul_assoc,Rat.mul_assoc (1-r),sub,
    Rat.div_mul_cancel nz,Rat.div_mul_cancel nz,Rat.div_mul_cancel nz,Rat.div_mul_cancel nz]
  grind

theorem Instance.premium {u : Rat} (h : Instance i B k O) (o : Opening i B k)
    (nonneg : 0 ≤ u) (tree : Builds i.G t.vertices t.edges)
    (raw : t.cost ≤ 2*(prizeRate u*mass (run i).trace (assigned i t.vertices) -
       prizeRate u*mass (run i).trace (assigned i O.vertices) + (1-explicit.kappa)*O.cost)) :
    baseGain (reserve i B) u (quote i B t).credit ≤ Boost.margin i B t := by
  have high : priceOf B O ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ o.unit
    rw [priceOf,Rat.div_mul_cancel (by have := o.unit;grind),Rat.one_mul]
    exact h.guess.above
  exact Boost.premium nonneg high (o.enough h) (o.collect t.vertices)
    (prize_scaled o.unit raw) (o.link_cost tree)

end KMST.Boost
