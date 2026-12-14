import KMST.Boost.Prune

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

variable {f g : Nat → Bool} {q : Site} {d : Rat} {ws : List Nat}

def optimize (i j : Input) (v : Rat) (vs : List Nat) : Trace → List Nat
  | [] => vs
  | (q,d)::T => update i j v T q d (optimize i j v vs T)

def minimize (i j : Input) (vs : List Nat) :=
  optimize i j (relative i j) vs (run j).trace

theorem reward_le (i : Input) (sub : us ⊆ vs) : reward i us ≤ reward i vs := by
  apply mass_mono (run_spec i).1.dual.positive
  intro x _ h
  obtain ⟨nr,hv⟩ := Bool.and_eq_true_iff.mp h
  have mem : x.1.owner ∈ outside i us := of_decide_eq_true hv
  obtain ⟨inside,free⟩ := List.mem_filter.mp mem
  exact Bool.and_eq_true_iff.mpr ⟨nr,decide_eq_true (List.mem_filter.mpr ⟨sub inside,free⟩)⟩

theorem optimize_spec (i j : Input) (vs : List Nat) (nn : 0 ≤ v)
    (hier : Hierarchy T) (nonneg : Nonneg T) : Best i j v T vs (optimize i j v vs T) := by
  induction T with
  | nil =>
    refine ⟨fun _ h => h,?_⟩
    intro f _ ws sub yes
    have inc : ws ⊆ vs.filter f := fun w h => List.mem_filter.mpr ⟨sub h,yes w h⟩
    have pos : 0 ≤ 1+tilt v := by have := (rates nn).1;unfold tilt;grind
    have := Rat.mul_le_mul_of_nonneg_left (reward_le i inc) pos
    simp only [profit,optimize,mass,total]
    grind
  | cons a T ih =>
    obtain ⟨q,d⟩ := a
    obtain ⟨pos,rest⟩ := List.forall_mem_cons.mp nonneg
    obtain ⟨st,tail⟩ := hier
    exact (ih tail rest).step st pos

theorem scaled_profit (h : Setup i B k) (j : Input) (v : Rat) (vs : List Nat) :
    benefitAt i j B v k vs * unitCost B =
      First.value j k + profit i j v (run j).trace vs := by
  have nz : unitCost B ≠ 0 := by have := h.unit;grind
  unfold benefitAt left collected funds profit reward
  rw [Rat.add_mul,Rat.mul_assoc (1+tilt v),Rat.div_mul_cancel nz,Rat.div_mul_cancel nz]
  unfold avoid
  grind

theorem minimum (o : Opening i B k) (l : Later i j v) (vs : List Nat) :
    Minimum i j B v k vs (minimize i j vs) := by
  rw [minimize,l.relative_eq o.low]
  have best := optimize_spec i j vs l.nn (hierarchy j) (run_spec j).1.dual.positive
  refine ⟨best.sub,?_⟩
  intro ws sub
  have bound := best.opt (fun _ => true) (by intro a ha u w hu hw;rfl) ws sub (fun _ _ => rfl)
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at bound
  apply Rat.le_of_mul_le_mul_right _ o.unit
  rw [scaled_profit o.toSetup,scaled_profit o.toSetup]
  grind

end KMST.Boost
