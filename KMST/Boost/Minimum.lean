import KMST.Boost.Drop

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

variable {P' Q' : List Edge}

def benefitAt (i j : Input) (B v : Rat) (k : Nat) (vs : List Nat) :=
  left j k B vs + (1+tilt v)*collected i B vs

structure Minimum (i j : Input) (B v : Rat) (k : Nat) (vs us : List Nat) : Prop where
  sub : us ⊆ vs
  optimal : ∀ ws, ws ⊆ vs → benefitAt i j B v k ws ≤ benefitAt i j B v k us

theorem collected_le (h : Setup i B k) (sub : us ⊆ vs) :
    collected i B us ≤ collected i B vs := by
  unfold collected funds
  apply Rat.le_of_mul_le_mul_right _ h.unit
  have nz : unitCost B ≠ 0 := by have := h.unit;grind
  rw [Rat.div_mul_cancel nz,Rat.div_mul_cancel nz]
  apply mass_mono (run_spec i).1.dual.positive
  intro x _ a
  obtain ⟨nr,hv⟩ := Bool.and_eq_true_iff.mp a
  have hv' : x.1.owner ∈ outside i us := of_decide_eq_true hv
  obtain ⟨mem,free⟩ := List.mem_filter.mp hv'
  exact Bool.and_eq_true_iff.mpr ⟨nr,decide_eq_true (List.mem_filter.mpr ⟨sub mem,free⟩)⟩

theorem collected_split (h : Setup i B k) (O : Tree) (vs : List Nat) :
    collected i B vs ≤ collected i B (common i O.vertices vs) + missing i B O vs := by
  have eq : outside i (common i O.vertices vs) = common i O.vertices vs := by
    apply List.filter_eq_self.mpr
    intro w hw
    exact (List.mem_filter.mp (List.mem_filter.mp hw).1).2
  unfold collected missing funds
  apply Rat.le_of_mul_le_mul_right _ h.unit
  have nz : unitCost B ≠ 0 := by have := h.unit;grind
  rw [eq,Rat.add_mul,Rat.div_mul_cancel nz,Rat.div_mul_cancel nz,Rat.div_mul_cancel nz]
  exact early_split _ _ _

theorem Minimum.drop (m : Minimum i j B v k vs us) (h : Instance i B k O)
    (l : Later i j v) {ws : List Nat} (sub : ws ⊆ vs) :
    left j k B ws + (1+tilt v)*(collected i B ws - collected i B us) +
      (v-tilt v)*missing i B O ws - delta j k B O ≤ left j k B us := by
  have hi := m.optimal _ (List.Subset.trans (common_sub i ws O.vertices) sub)
  have lo := h.drop l ws
  have pos : 0 ≤ 1+tilt v := by have := (rates l.nn).1;unfold tilt;grind
  have := Rat.mul_le_mul_of_nonneg_left (collected_split h.setup O ws) pos
  unfold benefitAt at hi
  grind

theorem Minimum.deletion (m : Minimum i j B v k vs us) (h : Instance i B k O)
    (l : Later i j v) (c : Comparison i O vs P Q) (c' : Comparison i O us P' Q') :
    Deletion (collected i B vs) (collected i B us)
      (missing i B O vs) (missing i B O us) (slack i B O vs P) (slack i B O us P') v
      (a + W (weight (reserve i B)) - X j k B - collected i B vs - left j k B vs) := by
  have : (v-tilt v)*missing i B O us ≤ delta j k B O := by
    have := m.drop h l m.sub
    grind
  exact ⟨collected_le h.setup m.sub,l.nn,h.setup.funds_nn _,h.setup.funds_nn _,
    c.early h,c'.early h,delta j k B O,_,_,_,rfl,c.strong h l,c'.strong h l,this,
    m.drop h l (fun _ x => x)⟩

end KMST.Boost
