import KMST.Flow.Limit

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Realize each chosen symbolic step as one admissible limiting block.
The sample decides which component pays. Exhaustion and coincident
edge events at the limit are allowed. -/
namespace KMST.Param
open Growth Search Flow

variable {i : Input} {p : Form} {h : History} {x z : Rat} {a : Resource}

def team (i : Input) (p : Form) (x : Rat) (h : History) := sites h (active i p x h)
def dt (i : Input) (p : Form) (x : Rat) (h : History) (a : Resource) :=
  delay i p h (active i p x h) a

theorem trace_step (i : Input) (p : Form) (x z : Rat) (h : History) (a : Resource) :
    realize (fire i p x h a).trace z =
      extend (realize h.trace z) (team i p x h) ((dt i p x h a).eval z) := by
  simp only [fire,advance,realize,List.map_append,List.map_map,Function.comp_def,
    team,dt,extend]

theorem next_legal (prev : Along x z (Legal i p h))
    (localRows : weak (rows x (checks i p x h)) z) (hit : winner i p x h = some a) :
    Along x z (Legal i p (fire i p x h a)) ∧ 0 ≤ (dt i p x h a).eval z := by
  have each (t : Rat) (lo : 0 < t) (hi : t ≤ 1) :
      Legal i p (fire i p x h a) (mix x z t) ∧ 0 ≤ (dt i p x h a).eval (mix x z t) := by
    have same := replay_signs localRows lo hi
    obtain ⟨hy,ok,nested⟩ := prev t lo hi
    have hx := prev.sample.1
    have ev := next_replay hx hy same
    rw [hit,Option.map_some] at ev
    refine ⟨⟨hy,?_,?_⟩,(event_spec ok.dual ev).2.1⟩
    · rw [fire_eval hx hy same];exact ok.stepInv ev
    · rw [fire_eval hx hy same];exact nested.stepNested _ _
  exact ⟨fun t lo hi => (each t lo hi).1,
    close_nonneg (x := x) (fun t lo hi => (each t lo hi).2)⟩

theorem prior_available (hx : 0 ≤ p.eval x) (hz : 0 ≤ p.eval z)
    (localRows : weak (rows x (checks i p x h)) z) {v : Nat} (hv : v ∈ i.vertices)
    (avail : Available (point i p z) (h.eval z).trace v) :
    Available (point i p x) (h.eval x).trace v := by
  rcases avail with fixed | paid
  · exact Or.inl fixed
  · apply Or.inr
    have mem : Resource.payer v ∈ i.resources := List.mem_append_right _ (List.mem_map_of_mem hv)
    have no := (weak_sign localRows (f := gap i p h (.payer v))
      (List.mem_append_left _ (List.mem_map_of_mem mem))).2
    rw [gap_eval hx,gap_eval hz] at no
    simp only [slack,Resource.cap,Resource.meter,allowance_uniform] at no
    grind

theorem team_distinct (i : Input) (p : Form) (x : Rat) (h : History) :
    (team i p x h).Nodup := by
  have nd : (active i p x h).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  unfold team sites
  generalize active i p x h = xs at *
  induction xs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih rest⟩
    intro hv
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp hv
    have same : w = v := congrArg Site.owner eq
    exact fresh (same ▸ hw)

theorem team_first (hx : 0 ≤ p.eval x) (hz : 0 ≤ p.eval z)
    (localRows : weak (rows x (checks i p x h)) z) {c : Site} (hc : c ∈ team i p x h) :
    FirstIn (point i p z) (h.eval z).trace c := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  let j := point i p x
  let s := h.eval x
  have picked : leader j s (s.color w) = some w := eq_of_beq (List.mem_filter.mp hw).2
  obtain ⟨_,l,r,eq,no⟩ := List.find?_eq_some_iff_append.mp picked
  refine ⟨l,r,eq,?_⟩
  intro v hv yes avail
  have mem : v ∈ priority j := by rw [eq];exact List.mem_append_left _ hv
  have index : v ∈ i.vertices := by
    rcases List.mem_cons.mp mem with rfl | m
    · exact List.mem_range.mpr i.validRoot
    rcases List.mem_append.mp m with m | m
    · exact (List.mem_filter.mp m).1
    · exact m
  have before := prior_available hx hz localRows index avail
  have eligibleV : eligible j s v = true := decide_eq_true before
  have hit : (s.color v == s.color w) = true := yes
  have earlier := no v hv
  simp only [hit,eligibleV] at earlier
  contradiction

theorem team_cover (hx : 0 ≤ p.eval x) (hz : 0 ≤ p.eval z)
    (localRows : weak (rows x (checks i p x h)) z) (v : Nat) (hv : v ∈ i.vertices)
    (avail : Available (point i p z) (h.eval z).trace v) :
    ∃ c ∈ team i p x h, c.side v = true := by
  have before := prior_available hx hz localRows hv avail
  have yes : eligible (point i p x) (h.eval x) v = true := decide_eq_true before
  obtain ⟨w,hw,col⟩ := find_eligible (i := point i p x) (h.eval x) hv yes
  exact ⟨site (h.eval x) w,List.mem_map.mpr ⟨w,hw,rfl⟩,beq_iff_eq.mpr col.symm⟩

theorem closure_at {s : State} (ok : Growth.Invariant i s) {S : Nat → Bool}
    (closed : Closed i s.trace S) : ∀ u v, s.color u = s.color v → S u = S v :=
  ok.closure S (fun e he => closed e (ok.tight e he).1 (recorded_height ok he))

theorem proper_batch {j : Input} {s : State} {b : Alarm}
    (ok : Growth.Invariant j s) (ev : next j s = some b) :
    ∃ c ∈ batch j s, ∃ v ∈ j.vertices, c.side v = false := by
  apply Classical.byContradiction
  intro no
  have full (c : Site) (hc : c ∈ batch j s) (v : Nat) (hv : v ∈ j.vertices) :
      c.side v = true := by
    cases eq : c.side v with
    | true => rfl
    | false => exact False.elim (no ⟨c,hc,v,hv,eq⟩)
  obtain ⟨pending,_,tight⟩ := event_spec ok.dual ev
  cases eq : b.item with
  | edge e =>
    rw [eq] at pending
    obtain ⟨he,diff⟩ := pending_info pending
    have root : site s j.root ∈ batch j s := List.mem_map.mpr ⟨_,root_leads j s,rfl⟩
    obtain ⟨hu,hv⟩ := j.G.endpoints _ he
    exact diff ((eq_of_beq (full _ root _ (List.mem_range.mpr hu))).trans
      (eq_of_beq (full _ root _ (List.mem_range.mpr hv))).symm)
  | payer v =>
    rw [eq] at pending tight
    have unspent := (pending_info pending).2.2
    have zero : rate (batch j s) (owner j v) = 0 := by
      apply rate_zero
      intro c hc
      simp [owner,nonroot,full _ hc _ (List.mem_range.mpr j.validRoot)]
    simp only [step,Resource.meter,Resource.cap,mass_extend,zero,Rat.mul_zero,Rat.add_zero] at tight
    grind

theorem block (prev : Along x z (Legal i p h))
    (localRows : weak (rows x (checks i p x h)) z) (hit : winner i p x h = some a) :
    Block (point i p z) (realize h.trace z) (team i p x h) ((dt i p x h a).eval z) := by
  obtain ⟨future,time⟩ := next_legal prev localRows hit
  obtain ⟨hz,ok,nested⟩ := closed_legal prev
  have hx := prev.sample.1
  have dual : Dual (point i p z)
      (extend (realize h.trace z) (team i p x h) ((dt i p x h a).eval z)) := by
    rw [← trace_step];exact (closed_legal future).2.1.dual
  have info {c : Site} (hc : c ∈ team i p x h) : c ∈ batch (point i p x) (h.eval x) := hc
  have ev := next_replay hx hx (h := h) (i := i) (fun _ _ => Same.refl _)
  rw [hit,Option.map_some] at ev
  refine ⟨time,team_distinct _ _ _ _,proper_batch prev.sample.2.1 ev,fun c hc => (site_info (info hc)).1,
    team_cover hx hz localRows,fun _ hc => team_first hx hz localRows hc,?_,?_,?_⟩
  · intro c hc outside
    have no : c.side i.root = false := by
      cases eq : c.side i.root with
      | false => rfl
      | true => exact False.elim (outside (priority_fixed (i := point i p x) (a := i.root) (info hc) List.mem_cons_self
          (List.mem_range.mpr i.validRoot) eq))
    have own : owner (point i p z) c.owner c = true := by
      change (!c.side i.root && (c.owner == c.owner)) = true
      simp [no]
    exact ⟨rate_pos hc own,dual.funds _ (site_info (info hc)).1 outside⟩
  · intro c hc S closed v inside
    rw [(site_info (info hc)).2.2] at inside
    exact closure_at ok closed v c.owner (eq_of_beq inside)
  · intro c hc e he cut
    have side := (site_info (info hc)).2.2
    have sep : (h.eval z).color e.u ≠ (h.eval z).color e.v := by
      intro eq
      change (h.eval x).color e.u = (h.eval x).color e.v at eq
      exact cut (by rw [side,side,eq])
    have rateEq : rate (team i p x h) (crosses e) =
        rate (team i p x h) (contains e.u) + rate (team i p x h) (contains e.v) :=
      edge_rate (point i p x) (h.eval x) sep
    have pos : 0 < rate (team i p x h) (crosses e) := rate_pos hc (decide_eq_true cut)
    rw [rateEq] at pos
    refine ⟨pos,?_⟩
    have load := dual.loads e (List.mem_append_left _ he)
    have before : mass (realize h.trace z) (crosses e) = heightSum (realize h.trace z) e :=
      external_height nested sep
    rw [mass_extend,rateEq,before] at load
    simp only [heightSum,height,mass_extend] at load ⊢
    grind

end KMST.Param
