import KMST.Boost.Travel

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

open Param Search

def scaleFirst := (a*(1+η))/(1-explicit.d)
def seedBudget (B : Rat) := scaleFirst * B

theorem seed_pos (pos : 0 < B) : 0 < seedBudget B :=
  Rat.mul_pos (by decide +kernel : 0 < scaleFirst) pos

theorem seed_exact (B : Rat) : KMST.threshold explicit (seedBudget B) = threshold B := by
  rw [KMST.threshold,seedBudget,← Rat.mul_assoc,
    show (1-explicit.d)*scaleFirst = a*(1+η) by decide +kernel,
    Rat.mul_assoc];rfl

theorem seed_guess (pos : 0 < B) : Guess explicit (seedBudget B) (seedBudget B) := by
  have nn := Rat.le_of_lt (seed_pos pos)
  have := Rat.mul_nonneg parameters_valid.small.2.2.1 nn
  exact ⟨nn,Rat.le_refl,by grind⟩

theorem seed_direct {out : Rat} (pos : 0 < B) (w : Witness (seedBudget B) out) :
    100000*out ≤ 193135*B := by
  cases w with
  | zero h => grind
  | fromRun g e hi hr =>
    have le := reduction parameters_valid g e (hi.bound (g.errors parameters_valid).1) hr
    rw [seedBudget,← Rat.mul_assoc] at le
    have := Rat.mul_le_mul_of_nonneg_right
      (by decide +kernel : explicit.ratio*scaleFirst ≤ 193135/100000) (Rat.le_of_lt pos)
    have bound : ∀ y z : Rat, y ≤ 193135/100000*z → 100000*y ≤ 193135*z := by intros;grind
    exact bound out B (Rat.le_trans le this)

theorem seed_high (pos : 0 < B) :
    rho explicit B < upper (seedBudget B) ∧ upper (seedBudget B) ≤ upper B := by
  have h := Rat.mul_lt_mul_of_pos_right
    (by decide +kernel : explicit.eta*explicit.eta < 4*(1+explicit.eta)*scaleFirst) pos
  have l := Rat.mul_le_mul_of_nonneg_right
    (by decide +kernel : 4*(1+explicit.eta)*scaleFirst ≤ 4*(1+explicit.eta)) (Rat.le_of_lt pos)
  unfold upper rho KMST.h seedBudget
  grind

theorem zero_price (tree : Feasible i.G k t) (sk : Skeleton i t.edges)
    (valid : i.fixed ⊆ i.vertices) (free : i.price = 0) :
    2*First.value i k ≤ t.cost := by
  have d := (run_spec i).1.dual
  have pay := sk.charge valid
  have cap := load_cap d (mandatory i) tree.tree.in_graph
  have nn := load_nonneg d.positive (fun s => !mandatory i s) t.edges
  let ext := i.vertices.filter (fun v => decide (v ∉ i.fixed))
  have funds := assigned_funds d (us := ext) (by simp [ext])
  have split : mass (run i).trace (nonroot i) ≤
      mass (run i).trace (meets i i.fixed) + mass (run i).trace (assigned i ext) := by
    apply mass_subadd d.positive
    intro x hx nr
    by_cases fixed : x.1.owner ∈ i.fixed
    · exact .inl (Bool.and_eq_true_iff.mpr ⟨nr,
        List.any_eq_true.mpr ⟨_,fixed,x.1.own⟩⟩)
    · exact .inr (Bool.and_eq_true_iff.mpr ⟨nr,decide_eq_true
        (List.mem_filter.mpr ⟨d.index x hx,decide_eq_true fixed⟩)⟩)
  unfold First.value Growth.lower Tree.cost
  rw [free,Rat.zero_mul] at funds ⊢
  grind

end KMST.Boost
