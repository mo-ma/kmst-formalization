import KMST.Growth.Load

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The direct compulsory link bounds every optional payment. This
argument only uses priority and feasibility of the edge loads. It also
applies to every intermediate state, before the final merger. -/
namespace KMST.Growth
section
variable [funding : Funding]

variable {i : Input} {s : State} {x : Site} {a v : Nat} {t : Trace} {tol : Rat}

theorem priority_fixed (h : x ∈ batch i s) (ha : a ∈ i.fixed)
    (va : a ∈ i.vertices) (hit : x.side a = true) : x.owner ∈ i.fixed := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  have same : s.color a = s.color w := eq_of_beq hit
  have chosen : leader i s (s.color w) = some w := eq_of_beq (List.mem_filter.mp hw).2
  let first := i.root :: i.vertices.filter (fun u => decide (u ∈ i.fixed))
  let test := fun u => (s.color u == s.color w) && eligible i s u
  have mem : a ∈ first :=
    List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨va,decide_eq_true ha⟩)
  have yes : test a = true := by simp [test,same,eligible,ha]
  change (first ++ i.vertices).find? test = some w at chosen
  rw [List.find?_append] at chosen
  cases eq : first.find? test with
  | none => exact False.elim (List.find?_eq_none.mp eq a mem yes)
  | some u =>
    rw [eq] at chosen
    have uw : u = w := Option.some.inj chosen
    subst u
    rcases List.mem_cons.mp (List.mem_of_find?_eq_some eq) with hr | h
    · change w ∈ i.fixed
      rw [hr];exact List.mem_cons_self
    · exact of_decide_eq_true (List.mem_filter.mp h).2

def Priority (i : Input) (t : Trace) : Prop :=
  ∀ y ∈ t, ∀ u ∈ i.fixed, u ∈ i.vertices → y.1.side u = true → y.1.owner ∈ i.fixed

theorem Priority.step {b : Alarm} (pr : Priority i s.trace) : Priority i (step i s b).trace := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact fun _ ha va hit => priority_fixed hz ha va hit
  · exact pr _ h

theorem run_priority (i : Input) : Priority i (run i).trace := by
  have loop (n : Nat) (s : State) (pr : Priority i s.trace) :
      Priority i (iterate i n s).trace := by
    induction n generalizing s with
    | zero => exact pr
    | succ n ih =>
      rw [iterate]
      cases next i s with
      | none => exact pr
      | some b => exact ih _ pr.step
  exact loop _ initial (by intro _ h; contradiction)

def Short (i : Input) (tol : Rat) : Prop :=
  ∀ u < i.G.n, ∃ e ∈ i.G.edges, e.u = u ∧ e.v ∈ i.fixed ∧ e.weight ≤ tol

theorem payment_le (d : Dual i t) (pr : Priority i t) (short : Short i tol)
    (hv : v < i.G.n) (out : v ∉ i.fixed) : mass t (owner i v) ≤ tol := by
  obtain ⟨e,he,hu,ha,le⟩ := short v hv
  have va := List.mem_range.mpr (i.G.endpoints _ he).2
  refine Rat.le_trans (mass_mono d.positive ?_)
    (Rat.le_trans (d.loads e (List.mem_append_left _ he)) le)
  intro y hy paid
  have own : y.1.owner = v := eq_of_beq (Bool.and_eq_true_iff.mp paid).2
  apply decide_eq_true
  intro same
  have hit : y.1.side e.v = true := by rw [← same,hu,← own]; exact y.1.own
  exact out (own ▸ pr y hy _ ha va hit)

theorem run_payment (short : Short i tol) (hv : v < i.G.n) (out : v ∉ i.fixed) :
    mass (run i).trace (owner i v) ≤ tol :=
  payment_le (run_spec i).1.dual (run_priority i) short hv out

end

variable {i : Input} {s : State} {v : Nat} {tol : Rat}

theorem high_active (d : Dual i s.trace) (pr : Priority i s.trace)
    (short : Short i tol) (high : tol < i.price) (hv : v < i.G.n) :
    ∃ w ∈ leaders i s, s.color w = s.color v := by
  have mem : v ∈ i.vertices := List.mem_range.mpr hv
  have active : eligible i s v = true := by
    apply decide_eq_true
    by_cases h : v ∈ i.fixed
    · exact Or.inl h
    · have := payment_le d pr short hv h
      exact Or.inr (by grind)
  exact find_eligible s mem active

def AllActive (i : Input) (p : Phase) :=
  ∀ v < i.G.n, ∃ w ∈ p.leaders, p.label w = p.label v

theorem high_phases (short : Short i tol) (high : tol < i.price) :
    ∀ p ∈ (run i).phases, AllActive i p := by
  have loop (n : Nat) (s : State) (d : Dual i s.trace) (pr : Priority i s.trace)
      (all : ∀ p ∈ s.phases, AllActive i p) :
      ∀ p ∈ (iterate i n s).phases, AllActive i p := by
    induction n generalizing s with
    | zero => exact all
    | succ n ih =>
      rw [iterate]
      cases ev : next i s with
      | none => exact all
      | some b =>
        apply ih _ (step_dual d ev) pr.step
        exact List.forall_mem_cons.mpr ⟨fun _ hv => high_active d pr short high hv,all⟩
  exact loop _ initial (initial_dual i) (by intro _ h;contradiction) (by simp [initial])

end KMST.Growth
