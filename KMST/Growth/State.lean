import KMST.Growth.Clock

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The deterministic state of ordinary growth. Component labels are
updated by replacing one label everywhere. The recorded edge order
is reversed. A list of phases preserves the inactive partition data. -/
namespace KMST.Growth
variable [funding : Funding]

structure Phase where
  label : Nat → Nat
  leaders : List Nat
  duration : Rat

structure State where
  color : Nat → Nat
  trace : Trace
  recorded : List Edge
  phases : List Phase

def initial : State := ⟨id, [], [], []⟩

def eligible (i : Input) (s : State) (v : Nat) :=
  decide (v ∈ i.fixed ∨ mass s.trace (owner i v) < allowance i v)

def priority (i : Input) := i.root :: (i.vertices.filter (fun v => decide (v ∈ i.fixed)) ++ i.vertices)

def leader (i : Input) (s : State) (color : Nat) :=
  (priority i).find? (fun v => (s.color v == color) && eligible i s v)

def leaders (i : Input) (s : State) :=
  i.vertices.filter fun v => leader i s (s.color v) == some v

def site (s : State) (v : Nat) : Site :=
  ⟨fun u => s.color u == s.color v, v, by simp⟩

def batch (i : Input) (s : State) := (leaders i s).map (site s)
def pending (i : Input) (s : State) := i.resources.filter (live i s.trace s.color)
def schedule (i : Input) (s : State) :=
  (pending i s).filterMap (alarm i s.trace (batch i s))
def next (i : Input) (s : State) := earliest (schedule i s)

def recolor (c : Nat → Nat) : Resource → Nat → Nat
  | .payer _ => c
  | .edge e => fun v => if c v = c e.v then c e.u else c v

def step (i : Input) (s : State) (b : Alarm) : State where
  color := recolor s.color b.item
  trace := extend s.trace (batch i s) b.time
  recorded := match b.item with
    | .edge e => e :: s.recorded
    | .payer _ => s.recorded
  phases := ⟨s.color, leaders i s, b.time⟩ :: s.phases

variable {i : Input} {s : State} {b : Alarm} {x : Site} {e : Edge} {v : Nat}

theorem root_leads (i : Input) (s : State) : i.root ∈ leaders i s := by
  have ha : eligible i s i.root = true := by simp [eligible, Input.fixed]
  simp [leaders, Input.vertices, i.validRoot, leader, priority, ha]

theorem site_info (hx : x ∈ batch i s) :
    x.owner ∈ i.vertices ∧ (x.owner ∈ i.fixed ∨ mass s.trace (owner i x.owner) < allowance i x.owner) ∧
    (∀ u, x.side u = (s.color u == s.color x.owner)) := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hv,hc⟩ := List.mem_filter.mp hw
  have hfind : leader i s (s.color w) = some w := eq_of_beq hc
  have test := List.find?_some hfind
  have el := (Bool.and_eq_true_iff.mp test).2
  exact ⟨hv, of_decide_eq_true el,fun _ => rfl⟩

theorem unique_site {y : Site} (hx : x ∈ batch i s) (hy : y ∈ batch i s)
    (same : s.color x.owner = s.color y.owner) : x = y := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  have h₁ : leader i s (s.color v) = some v := eq_of_beq (List.mem_filter.mp hv).2
  have h₂ : leader i s (s.color w) = some w := eq_of_beq (List.mem_filter.mp hw).2
  change s.color v = s.color w at same
  rw [same, h₂] at h₁
  exact congrArg (site s) (Option.some.inj h₁).symm

theorem no_internal_load (i : Input) (same : s.color e.u = s.color e.v) :
    rate (batch i s) (crosses e) = 0 := by
  apply rate_zero
  intro x hx
  have h := (site_info hx).2.2
  simp [crosses, h, same]

theorem no_spent_payment (outside : v ∉ i.fixed)
    (spent : ¬mass s.trace (owner i v) < allowance i v) :
    rate (batch i s) (owner i v) = 0 := by
  apply rate_zero
  intro x hx
  have h := (site_info hx).2.1
  have ne : x.owner ≠ v := by intro eq; rw [eq] at h; grind
  simp [owner, ne]

theorem pending_edge (he : e ∈ i.G.edges) (sep : s.color e.u ≠ s.color e.v) :
    Resource.edge e ∈ pending i s :=
  List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩),
    decide_eq_true sep⟩

theorem pending_payer (hv : v ∈ i.vertices) (out : v ∉ i.fixed)
    (unspent : mass s.trace (owner i v) < allowance i v) : Resource.payer v ∈ pending i s :=
  List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩),
    decide_eq_true ⟨out,unspent⟩⟩

theorem pending_info {a : Resource} (ha : a ∈ pending i s) :
    match a with
    | .edge f => f ∈ i.G.edges ∧ s.color f.u ≠ s.color f.v
    | .payer u => u ∈ i.vertices ∧ u ∉ i.fixed ∧ mass s.trace (owner i u) < allowance i u := by
  cases a <;> simp [pending, Input.resources, live] at ha ⊢ <;> exact ha

theorem slack_nonneg (d : Dual i s.trace) {a : Resource} (ha : a ∈ pending i s) :
    0 ≤ slack i s.trace a := by
  have info := pending_info ha
  cases a with
  | edge f =>
    have := d.loads f (List.mem_append_left _ info.1)
    unfold slack
    simp only [Resource.cap,Resource.meter]
    grind
  | payer u =>
    have := info.2.2
    unfold slack
    simp only [Resource.cap,Resource.meter]
    grind

theorem event_spec (d : Dual i s.trace) (ev : next i s = some b) :
    b.item ∈ pending i s ∧ 0 ≤ b.time ∧
    mass (step i s b).trace (b.item.meter i) = b.item.cap i :=
  attained ev (fun _ ha => slack_nonneg d ha)

theorem reverse_load (u : Trace) (f : Edge) :
    mass u (crosses f.flip) = mass u (crosses f) := by
  have he : crosses f.flip = crosses f := by
    funext a
    simp [crosses,Edge.flip,ne_comm]
  rw [he]

theorem step_loads (d : Dual i s.trace) (ev : next i s = some b)
    (he : e ∈ i.G.edges) : mass (step i s b).trace (crosses e) ≤ e.weight := by
  by_cases same : s.color e.u = s.color e.v
  · simp only [step, mass_extend, no_internal_load i same, Rat.mul_zero, Rat.add_zero]
    exact d.loads e (List.mem_append_left _ he)
  · have h := pending_edge he same
    exact safe_time ev h (slack_nonneg d h)

theorem step_dual (d : Dual i s.trace) (ev : next i s = some b) :
    Dual i (step i s b).trace := by
  have ht := (event_spec d ev).2.1
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      exact ht
    · exact d.positive a ha
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact (site_info hx).1
    · exact d.index a ha
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact step_loads d ev hf
    · obtain ⟨orig,hg,rfl⟩ := List.mem_map.mp hf
      rw [reverse_load]
      exact step_loads d ev hg
  · intro u hu out
    by_cases pos : mass s.trace (owner i u) < allowance i u
    · have h := pending_payer hu out pos
      exact safe_time ev h (slack_nonneg d h)
    · simp only [step,mass_extend,no_spent_payment out pos,Rat.mul_zero,Rat.add_zero]
      exact d.funds u hu out

theorem initial_dual (i : Input) : Dual i initial.trace :=
  ⟨by intro _ h; contradiction, by intro _ h; contradiction,
    fun e _ => e.nonneg, fun v _ _ => funding.nonneg i v⟩

end KMST.Growth
