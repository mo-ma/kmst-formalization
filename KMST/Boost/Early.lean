import KMST.Boost.Arcs

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

theorem free_owner {x : Site × Rat} (valid : i.fixed ⊆ i.vertices)
    (mem : x ∈ (run i).trace) (unfixed : x.1.owner ∉ i.fixed) :
    mandatory i x.1 = false := by
  cases eq : mandatory i x.1 with
  | false => rfl
  | true =>
    obtain ⟨w,hw,hit⟩ := List.any_eq_true.mp eq
    exact False.elim (unfixed (run_priority i x mem w hw (valid hw) hit))

theorem early_hit (valid : i.fixed ⊆ i.vertices) (vs : List Nat) :
    mass (run i).trace (assigned i (outside i vs)) ≤ mass (run i).trace (discount i vs) := by
  apply mass_mono (run_spec i).1.dual.positive
  intro x hx h
  have hv : x.1.owner ∈ outside i vs := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  obtain ⟨hv,out⟩ := List.mem_filter.mp hv
  exact Bool.and_eq_true_iff.mpr ⟨by rw [free_owner valid hx (of_decide_eq_true out)];rfl,
    List.any_eq_true.mpr ⟨_,hv,x.1.own⟩⟩

def common (i : Input) (O vs : List Nat) := (outside i vs).filter (fun w => decide (w ∈ O))

theorem common_paid (valid : i.fixed ⊆ i.vertices)
    (paths : Connects i.root (terminals i O vs) P) :
    mass (run i).trace (assigned i (common i O vs)) ≤
      load (run i).trace (fun s => !mandatory i s) P := by
  apply mass_cover (run_spec i).1.dual.positive P (fun e s => !mandatory i s && crosses e s)
  intro x hx h
  obtain ⟨nr,own⟩ := Bool.and_eq_true_iff.mp h
  have hv : x.1.owner ∈ common i O vs := of_decide_eq_true own
  obtain ⟨out,ho⟩ := List.mem_filter.mp hv
  obtain ⟨mem,free⟩ := List.mem_filter.mp out
  have term : terminals i O vs x.1.owner := .inr ⟨of_decide_eq_true ho,mem⟩
  have hr : x.1.side i.root = false := by simpa [nonroot] using nr
  obtain ⟨e,he,cut⟩ := boundary_pos.mp
    (paths.cross (s := x.1) term (by rw [x.1.own,hr];decide))
  exact ⟨e,he,Bool.and_eq_true_iff.mpr
    ⟨by rw [free_owner valid hx (of_decide_eq_true free)];rfl,decide_eq_true cut⟩⟩

theorem early_split (i : Input) (O vs : List Nat) :
    mass (run i).trace (assigned i (outside i vs)) ≤
      mass (run i).trace (assigned i (common i O vs)) +
      mass (run i).trace (assigned i (extra i O vs)) := by
  apply mass_subadd (run_spec i).1.dual.positive
  intro x hx h
  obtain ⟨nr,own⟩ := Bool.and_eq_true_iff.mp h
  have hv : x.1.owner ∈ outside i vs := of_decide_eq_true own
  by_cases ho : x.1.owner ∈ O
  · have mem : x.1.owner ∈ common i O vs := List.mem_filter.mpr ⟨hv,decide_eq_true ho⟩
    exact .inl (Bool.and_eq_true_iff.mpr ⟨nr,decide_eq_true mem⟩)
  · have mem := (extra_spec i O vs x.1.owner).mpr
      ⟨(run_spec i).1.dual.index x hx,(List.mem_filter.mp hv).1,ho⟩
    exact .inr (Bool.and_eq_true_iff.mpr ⟨nr,decide_eq_true mem⟩)

theorem early_charge (tree : Builds i.G O es) (fixed : i.fixed ⊆ O)
    (paths : Connects i.root (terminals i O vs) P) (divided : es.Perm (P++Q))
    (sk : Skeleton i es) :
    2*mass (run i).trace (assigned i i.fixed) + mass (run i).trace (assigned i (outside i vs)) -
      mass (run i).trace (assigned i (extra i O vs)) ≤ total Edge.weight P := by
  have valid : i.fixed ⊆ i.vertices := fun _ h => List.mem_range.mpr (tree.valid _ (fixed h))
  obtain ⟨sub⟩ := clipped tree paths divided sk
  have d := (run_spec i).1.dual
  have := d.assigned_le i.fixed
  have := sub.charge valid
  have := early_split i O vs
  have := common_paid valid paths
  have inG : P ⊆ i.G.oriented :=
    fun _ h => tree.in_graph (divided.symm.subset (List.mem_append_left _ h))
  have := load_cap d (mandatory i) inG
  grind

end KMST.Boost
