import KMST.Growth.State

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Linear event bound. Every event removes a component label or
exhausts a previously positive individual balance, including tied events. -/
namespace KMST.Growth
variable [funding : Funding]

variable {i : Input} {s : State} {b : Alarm}

theorem stays {u v : Nat} (a : Resource) (eq : s.color u = s.color v) :
    recolor s.color a u = recolor s.color a v := by
  cases a <;> simp [recolor, eq]

theorem step_tight (d : Dual i s.trace) (ev : next i s = some b)
    {f : Edge} (hb : b.item = .edge f) :
    f ∈ i.G.edges ∧ s.color f.u ≠ s.color f.v ∧
    (step i s b).color f.u = (step i s b).color f.v ∧
    mass (step i s b).trace (crosses f) = f.weight := by
  obtain ⟨ha,_,ht⟩ := event_spec d ev
  rw [hb] at ha ht
  obtain ⟨he,ne⟩ := pending_info ha
  exact ⟨he,ne,by simp [step,hb,recolor],ht⟩

structure Invariant (i : Input) (s : State) : Prop where
  dual : Dual i s.trace
  inRange : ∀ v < i.G.n, s.color v < i.G.n
  stable : ∀ v, s.color (s.color v) = s.color v
  tight : ∀ e ∈ s.recorded, e ∈ i.G.edges ∧ s.color e.u = s.color e.v ∧
    mass s.trace (crosses e) = e.weight
  closure : ∀ P : Nat → Bool, (∀ e ∈ s.recorded, P e.u = P e.v) →
    ∀ u v, s.color u = s.color v → P u = P v
  size : s.trace.length ≤ s.phases.length * i.G.n

theorem inv_start (i : Input) : Invariant i initial where
  dual := initial_dual i
  inRange := fun _ h => h
  stable := fun _ => rfl
  tight := by intro _ h; contradiction
  closure := fun P _ _ _ eq => congrArg P eq
  size := by simp [initial]

theorem Invariant.stepInv (h : Invariant i s) (ev : next i s = some b) :
    Invariant i (step i s b) := by
  have keep : s.recorded ⊆ (step i s b).recorded := by
    simp only [step]
    cases b.item <;> simp
  have old {e : Edge} (he : e ∈ s.recorded) :
      e ∈ i.G.edges ∧ (step i s b).color e.u = (step i s b).color e.v ∧
      mass (step i s b).trace (crosses e) = e.weight := by
    obtain ⟨present,same,tight⟩ := h.tight _ he
    refine ⟨present, stays b.item same, ?_⟩
    simp only [step,mass_extend,no_internal_load i same,tight,Rat.mul_zero,Rat.add_zero]
  constructor
  · exact step_dual h.dual ev
  · intro v hv
    change recolor s.color b.item v < _
    cases alarmId : b.item with
    | payer => exact h.inRange v hv
    | edge e =>
      have he := (step_tight h.dual ev alarmId).1
      simp only [recolor]
      split
      · exact h.inRange _ (i.G.endpoints e he).1
      · exact h.inRange v hv
  · intro v
    simp only [step]
    cases alarmId : b.item with
    | payer => exact h.stable v
    | edge e =>
      have ne := (step_tight h.dual ev alarmId).2.1
      simp only [recolor]
      split <;> simp_all [h.stable]
  · intro e he
    simp only [step] at he
    cases alarmId : b.item with
    | payer v => rw [alarmId] at he; exact old he
    | edge f =>
      rw [alarmId] at he
      rcases List.mem_cons.mp he with rfl | hm
      · obtain ⟨hi,_,hs,ht⟩ := step_tight h.dual ev alarmId
        exact ⟨hi,hs,ht⟩
      · exact old hm
  · intro P agree u v same
    have prev := h.closure P (fun e he => agree e (keep he))
    simp only [step] at same
    cases alarmId : b.item with
    | payer w => rw [alarmId] at same; exact prev _ _ same
    | edge e =>
      have add := agree e (by simp [step,alarmId])
      rw [alarmId] at same
      simp only [recolor] at same
      split at same <;> split at same <;> grind
  · have hl : (leaders i s).length ≤ i.G.n := by
      have hle := List.length_filter_le (fun v => leader i s (s.color v) == some v) i.vertices
      simpa [Input.vertices,leaders] using hle
    have := h.size
    simp only [step, extend, batch, List.length_append, List.length_map, List.length_cons,
      Nat.succ_mul]
    omega

def labels (i : Input) (s : State) :=
  i.vertices.filter (fun v => decide (s.color v = v))
def solvent (i : Input) (s : State) :=
  i.vertices.filter (fun v => decide (mass s.trace (owner i v) < allowance i v))
def potential (i : Input) (s : State) := (labels i s).length + (solvent i s).length

private theorem filter_sub {p q : Nat → Bool} (l : List Nat)
    (imp : ∀ x, p x = true → q x = true) : (l.filter p).Sublist (l.filter q) := by
  have eq : (l.filter q).filter p = l.filter p := by
    rw [List.filter_filter]
    have h : (fun x => p x && q x) = p := by
      funext x
      cases hp : p x with
      | false => simp
      | true => simp [imp x hp]
    rw [h]
  rw [← eq]
  exact List.filter_sublist

private theorem strict_length {xs ys : List Nat} (sub : xs.Sublist ys)
    {v : Nat} (hv : v ∈ ys) (no : v ∉ xs) : xs.length < ys.length := by
  have := sub.length_le
  have hn : xs.length ≠ ys.length := fun he => no ((sub.eq_of_length he).symm ▸ hv)
  omega

theorem progress (h : Invariant i s) (ev : next i s = some b) :
    potential i (step i s b) < potential i s ∧
    (labels i (step i s b)).length + (step i s b).recorded.length ≤
      (labels i s).length + s.recorded.length := by
  obtain ⟨fromList,dt,full⟩ := event_spec h.dual ev
  have ls : (labels i (step i s b)).Sublist (labels i s) := by
    apply filter_sub
    intro v hv
    have eq : (step i s b).color v = v := of_decide_eq_true hv
    apply decide_eq_true
    simp only [step] at eq
    cases ha : b.item with
    | payer => rw [ha] at eq; exact eq
    | edge e =>
      rw [ha] at eq
      simp only [recolor] at eq
      split at eq
      · exact (congrArg s.color eq.symm).trans ((h.stable _).trans eq)
      · exact eq
  have ss : (solvent i (step i s b)).Sublist (solvent i s) := by
    apply filter_sub
    intro v hv
    have paid : mass (step i s b).trace (owner i v) < allowance i v := of_decide_eq_true hv
    simp only [step,mass_extend] at paid
    have := Rat.mul_nonneg dt (rate_nonneg (batch i s) (owner i v))
    exact decide_eq_true (by grind)
  unfold potential
  have h₁ := ls.length_le
  have h₂ := ss.length_le
  cases ha : b.item with
  | edge e =>
    obtain ⟨he,ne,_,_⟩ := step_tight h.dual ev ha
    have hv : s.color e.v ∈ labels i s := List.mem_filter.mpr
      ⟨List.mem_range.mpr (h.inRange _ (i.G.endpoints e he).2), decide_eq_true (h.stable _)⟩
    have no : s.color e.v ∉ labels i (step i s b) := by
      intro hm
      have eq : (step i s b).color (s.color e.v) = s.color e.v :=
        of_decide_eq_true (List.mem_filter.mp hm).2
      simp [step,ha,recolor,h.stable,ne] at eq
    have := strict_length ls hv no
    have recLen : (step i s b).recorded.length = s.recorded.length + 1 := by simp [step,ha]
    omega
  | payer v =>
    rw [ha] at full fromList
    obtain ⟨hv,_,unspent⟩ := pending_info fromList
    have before : v ∈ solvent i s := List.mem_filter.mpr ⟨hv,decide_eq_true unspent⟩
    have no : v ∉ solvent i (step i s b) := by
      intro hm
      have hn : mass (step i s b).trace (owner i v) < allowance i v :=
        of_decide_eq_true (List.mem_filter.mp hm).2
      change mass (step i s b).trace (owner i v) = allowance i v at full
      grind
    have := strict_length ss before no
    have recLen : (step i s b).recorded.length = s.recorded.length := by simp [step,ha]
    omega

theorem decreases (h : Invariant i s) (ev : next i s = some b) :
    potential i (step i s b) < potential i s :=
  (progress h ev).1

def iterate (i : Input) : Nat → State → State
  | 0, u => u
  | n+1, u => match next i u with
    | none => u
    | some ev => iterate i n (step i u ev)

def run (i : Input) := iterate i (2 * i.G.n) initial

theorem iterate_spec (fuel : Nat) (h : Invariant i s) (enough : potential i s ≤ fuel) :
    let final := iterate i fuel s
    Invariant i final ∧ next i final = none ∧ final.phases.length ≤ s.phases.length + fuel := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨h, ?_, Nat.le_refl _⟩
    change next i s = none
    cases ev : next i s with
    | none => rfl
    | some b => have := decreases h ev; omega
  | succ n ih =>
    rw [iterate]
    cases ev : next i s with
    | none => exact ⟨h,ev, Nat.le_add_right _ _⟩
    | some b =>
      have := decreases h ev
      obtain ⟨ok,done,hlen⟩ := ih (h.stepInv ev) (by omega)
      refine ⟨ok,done,?_⟩
      simp only [step,List.length_cons] at hlen
      exact Nat.le_trans hlen (by omega)

theorem run_spec (i : Input) :
    Invariant i (run i) ∧ next i (run i) = none ∧ (run i).phases.length ≤ 2*i.G.n := by
  have bound : potential i initial ≤ 2 * i.G.n := by
    have aux (p : Nat → Bool) : (i.vertices.filter p).length ≤ i.G.n := by
      simpa [Input.vertices] using List.length_filter_le p i.vertices
    unfold potential labels solvent
    rw [Nat.two_mul]
    exact Nat.add_le_add (aux _) (aux _)
  obtain ⟨ok,done,size⟩ := iterate_spec _ (inv_start i) bound
  exact ⟨ok,done,by simpa [initial,run] using size⟩

end KMST.Growth
