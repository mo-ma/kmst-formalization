import KMST.Boost.Optimize

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

def off (xs ys : List Nat) := xs.filter (fun w => decide (w ∉ ys))
def on (xs ys : List Nat) := xs.filter (fun w => decide (w ∈ ys))

theorem off_eq (xs ys : List Nat) :
    xs.filter (fun w => !decide (w ∈ ys)) = off xs ys := by simp [off]

theorem collected_add (h : Setup i B k) (xs ys : List Nat) :
    collected i B xs = collected i B (on xs ys) + collected i B (off xs ys) := by
  have eq := reward_split i (fun w => decide (w ∈ ys)) xs
  rw [off_eq] at eq
  have nz : unitCost B ≠ 0 := by have := h.unit;grind
  change reward i xs/unitCost B = reward i (on xs ys)/unitCost B + reward i (off xs ys)/unitCost B
  suffices p : reward i xs/unitCost B*unitCost B =
      (reward i (on xs ys)/unitCost B + reward i (off xs ys)/unitCost B)*unitCost B by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ h.unit <;> rw [p] <;>
      exact Rat.le_refl
  rw [Rat.add_mul,Rat.div_mul_cancel nz,Rat.div_mul_cancel nz,Rat.div_mul_cancel nz]
  exact eq

theorem Instance.missing_eq (h : Instance i B k O) (vs : List Nat) :
    missing i B O vs = collected i B (off vs O.vertices) := by
  have d := (run_spec i).1.dual
  have same (x : Site × Rat) (hx : x ∈ (run i).trace) :
      x.1.owner ∈ extra i O.vertices vs ↔ x.1.owner ∈ outside i (off vs O.vertices) := by
    rw [extra_spec]
    simp only [off,outside,List.mem_filter,decide_eq_true_eq]
    have fix : x.1.owner ∈ i.fixed → x.1.owner ∈ O.vertices := fun m => h.ready.fixed m
    have := d.index x hx
    grind
  have eq : mass (run i).trace (assigned i (extra i O.vertices vs)) =
      mass (run i).trace (assigned i (outside i (off vs O.vertices))) := by
    apply Rat.le_antisymm <;> apply mass_mono d.positive <;>
      intro x hx m <;> simpa only [assigned,same x hx] using m
  unfold missing collected funds
  rw [eq]

def missed (i : Input) (B : Rat) (vs : List Nat) (t : Tree) :=
  collected i B (off vs t.vertices)

theorem predict_coverage (h : Instance i B k O) (vs : List Nat) (t : Tree) :
    collected i B vs - missed i B vs t ≤ collected i B t.vertices ∧
    missing i B O vs - missed i B vs t ≤ missing i B O t.vertices ∧
    collected i B vs - missing i B O vs - missed i B vs t ≤
      collected i B t.vertices - missing i B O t.vertices := by
  have eq := collected_add h.setup vs t.vertices
  have inside : on vs t.vertices ⊆ t.vertices :=
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have lo := collected_le h.setup inside
  have mid := collected_add h.setup vs O.vertices
  have mt := collected_add h.setup t.vertices O.vertices
  have cover (f : Nat → Bool) :
      collected i B (vs.filter f) ≤ collected i B (t.vertices.filter f) +
        collected i B (off vs t.vertices) := by
    have lp : on (vs.filter f) t.vertices ⊆ t.vertices.filter f := by
      intro w hw
      obtain ⟨a,b⟩ := List.mem_filter.mp hw
      exact List.mem_filter.mpr ⟨of_decide_eq_true b,(List.mem_filter.mp a).2⟩
    have rp : off (vs.filter f) t.vertices ⊆ off vs t.vertices :=
      List.filter_subset _ List.filter_sublist.subset
    have := collected_le h.setup lp
    have := collected_le h.setup rp
    have := collected_add h.setup (vs.filter f) t.vertices
    grind
  have := cover (fun w => decide (w ∈ O.vertices))
  have := cover (fun w => decide (w ∉ O.vertices))
  rw [h.missing_eq,h.missing_eq]
  unfold missed on off at *
  grind

end KMST.Boost
