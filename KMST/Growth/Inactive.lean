import KMST.Growth.Payments

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Inactive components at positive duration. Every vertex of such
a component spent its full budget on sites contained in the component.
We enumerate components by their members, allowing repeated copies. -/
namespace KMST.Growth
section
variable [funding : Funding]

def Phase.group (p : Phase) (v : Nat) : Site :=
  ⟨fun u => p.label u == p.label v,v,by simp⟩

def Phase.idle (p : Phase) (v : Nat) :=
  decide (0 < p.duration) && !(p.leaders.any (fun w => p.label w == p.label v))

def Phase.inactive (p : Phase) (i : Input) :=
  (i.vertices.filter p.idle).map p.group

def inactive (i : Input) := (run i).phases.flatMap (fun p => p.inactive i)

def Paid (i : Input) (t : Trace) (c : Site) :=
  ∀ u ∈ i.vertices, c.side u = true → u ∉ i.fixed ∧ mass t (owner i u) = allowance i u ∧
    ∀ x ∈ t, x.1.owner = u → ∀ v, x.1.side v = true → c.side v = true

def Nested (s : State) :=
  ∀ x ∈ s.trace, ∀ v, x.1.side v = true → s.color v = s.color x.1.owner

variable {i : Input} {s : State} {c : Site} {b : Alarm} {p : Phase} {v : Nat}

theorem idle_iff : p.idle v = true ↔
    0 < p.duration ∧ ∀ w ∈ p.leaders, p.label w ≠ p.label v := by
  simp [Phase.idle,List.any_eq_false]

theorem Nested.stepNested (h : Nested s) (i : Input) (b : Alarm) : Nested (step i s b) := by
  intro x hx v hit
  apply stays
  rcases List.mem_append.mp hx with now | old
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp now
    change z.side v = true at hit
    rw [(site_info hz).2.2] at hit
    exact eq_of_beq hit
  · exact h x old v hit

theorem Paid.later (paid : Paid i s.trace c) (b : Alarm) : Paid i (step i s b).trace c := by
  intro u hu hit
  obtain ⟨out,spent,inside⟩ := paid u hu hit
  have no : ¬mass s.trace (owner i u) < allowance i u := by grind
  refine ⟨out,?_,?_⟩
  · simp only [step,mass_extend,no_spent_payment out no,Rat.mul_zero,Rat.add_zero,spent]
  · intro x hx own
    rcases List.mem_append.mp hx with now | old
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp now
      have choice := (site_info hz).2.1
      change z.owner = u at own
      rw [own] at choice
      exact False.elim (choice.elim out no)
    · exact inside _ old own

def current (i : Input) (s : State) (b : Alarm) : Phase := ⟨s.color,leaders i s,b.time⟩

theorem inactive_paid (d : Dual i s.trace) (nested : Nested s)
    (hc : c ∈ (current i s b).inactive i) : Paid i s.trace c := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  have idle := (idle_iff.mp (List.mem_filter.mp ha).2).2
  intro u hu same
  have eq : s.color u = s.color a := eq_of_beq same
  have no : ¬(u ∈ i.fixed ∨ mass s.trace (owner i u) < allowance i u) := by
    intro choice
    obtain ⟨w,hw,col⟩ := find_eligible s hu (decide_eq_true choice)
    exact idle w hw (col.trans eq)
  have out : u ∉ i.fixed := fun h => no (Or.inl h)
  have le := d.funds u hu out
  refine ⟨out,by grind,?_⟩
  intro x hx own v hit
  have ne := nested x hx v hit
  rw [own] at ne
  exact beq_iff_eq.mpr (ne.trans eq)

theorem run_paid (hc : c ∈ inactive i) : Paid i (run i).trace c := by
  have loop (n : Nat) (s : State) (d : Dual i s.trace) (nested : Nested s)
      (hist : ∀ p ∈ s.phases, ∀ a ∈ p.inactive i, Paid i s.trace a) :
      let u := iterate i n s
      ∀ p ∈ u.phases, ∀ a ∈ p.inactive i, Paid i u.trace a := by
    induction n generalizing s with
    | zero => exact hist
    | succ n ih =>
      rw [iterate]
      cases ev : next i s with
      | none => exact hist
      | some b =>
        apply ih _ (step_dual d ev) (nested.stepNested i b)
        intro p hp a ha
        apply Paid.later
        rcases List.mem_cons.mp hp with rfl | old
        · exact inactive_paid (b := b) d nested ha
        · exact hist _ old _ ha
  obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp hc
  exact loop _ initial (initial_dual i) (by intro _ h;contradiction) (by simp [initial]) p hp c ha

end

variable {i : Input} {s : State} {v : Nat}

theorem high_inactive {tol : Rat} (short : Short i tol) (high : tol < i.price) :
    inactive i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨u,hu,_⟩ := List.mem_map.mp hc
  obtain ⟨mem,idle⟩ := List.mem_filter.mp hu
  obtain ⟨w,hw,eq⟩ := high_phases short high p hp _ (List.mem_range.mp mem)
  exact (idle_iff.mp idle).2 _ hw eq

theorem inactive_count (i : Input) : (inactive i).length ≤ 2 * i.G.n ^ 2 := by
  have sum (ps : List Phase) :
      (ps.flatMap (fun p => p.inactive i)).length ≤ ps.length * i.G.n := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have le : (p.inactive i).length ≤ i.G.n := by
        rw [Phase.inactive,List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  rw [Nat.pow_two,← Nat.mul_assoc]
  exact Nat.le_trans (sum _) (Nat.mul_le_mul_right _ (run_spec i).2.2)

end KMST.Growth
