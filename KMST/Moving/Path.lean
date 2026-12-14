import KMST.Moving.Closure

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Moving
open Growth Search Param Flow
variable {g : Segment} {h : Draft} {x z : Rat} {a : Slot}

theorem trace_step :
    ((advance g x h a).eval z).trace =
      extend (h.eval z).trace (group g x h) ((durationLine g x h a).eval z) := by
  simp only [Draft.eval,History.eval,advance,Param.advance,group,realize,extend,durationLine,
    List.map_append,List.map_map,Function.comp_def]

theorem block (prev : Along x z (Legal g h)) (nn : 0 ≤ z)
    (localRows : weak (rows x (checks g h x)) z) (hit : winner g h x = some a) :
    Block (g.atFee z) (h.eval z).trace (group g x h) ((durationLine g x h a).eval z) := by
  obtain ⟨future,time⟩ := next_legal prev localRows hit
  obtain ⟨_,_,ok,nested⟩ := closed_legal prev nn
  have dual : Dual (g.atFee z)
      (extend (h.eval z).trace (group g x h) ((durationLine g x h a).eval z)) := by
    rw [← trace_step];exact (closed_legal future nn).2.2.1.dual
  have info {c : Site} (hc : c ∈ group g x h) : c ∈ batch (g.atFee x) (h.eval x) := by
    rw [batch_eq];exact hc
  have ev := next_eq g h prev.sample.1
  rw [hit,Option.map_some] at ev
  have proper := proper_batch prev.sample.2.2.1 ev
  rw [batch_eq] at proper
  have old : weak (rows x (Param.checks g.input g.price x h.body)) z := by
    simp only [checks,rows,List.flatMap_append,weak,List.forall_mem_append] at localRows
    exact localRows.1
  have cover := team_cover (constant_price g x) (constant_price g z) old
  have first := @team_first _ _ _ _ _ _ (constant_price g x) (constant_price g z) old
  have pz : point g.input g.price z = g.input := by simp [point,Segment.price,g.input.priceNonneg]
  rw [pz] at cover first
  refine ⟨time,team_distinct _ _ _ _,proper,fun c hc => (site_info (info hc)).1,
    cover,fun _ hc => first hc,?_,?_,?_⟩
  · intro c hc outside
    have no : c.side g.input.root = false := by
      cases eq : c.side g.input.root with
      | false => rfl
      | true => exact False.elim (outside (priority_fixed (i := g.atFee x) (a := g.input.root) (info hc) List.mem_cons_self
          (List.mem_range.mpr g.input.validRoot) eq))
    have own : owner (g.atFee z) c.owner c = true := by
      change (!c.side g.input.root && (c.owner == c.owner)) = true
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
    have rateEq : rate (group g x h) (crosses e) =
        rate (group g x h) (contains e.u) + rate (group g x h) (contains e.v) :=
      by rw [← batch_eq];exact edge_rate (g.atFee x) (h.eval x) sep
    have pos : 0 < rate (group g x h) (crosses e) := rate_pos hc (decide_eq_true cut)
    rw [rateEq] at pos
    refine ⟨pos,?_⟩
    have load := dual.loads e (List.mem_append_left _ he)
    have before : mass ((h.eval z).trace) (crosses e) = heightSum ((h.eval z).trace) e :=
      external_height nested sep
    rw [mass_extend,rateEq,before] at load
    simp only [heightSum,height,mass_extend] at load ⊢
    grind

def Final (g : Segment) (h : Draft) :=
  ∀ v < g.input.G.n, h.body.color v = h.body.color g.input.root

theorem completed (valid : Along x z (Legal g h)) (nn : 0 ≤ z) (final : Final g h) :
    Finished (g.atFee z) (h.eval z).trace := by
  intro S closed v hv
  exact closure_at (closed_legal valid nn).2.2.1 closed v _ (final v (List.mem_range.mp hv))

theorem limiting_path (n : Nat) (prev : Along x z (Legal g h)) (nn : 0 ≤ z)
    (valid : weak (rows x (follow g x n h).tests) z)
    (final : Final g (follow g x n h).out) :
    Along x z (Legal g (follow g x n h).out) ∧
    ∃ m ≤ n, Flow.Path (g.atFee z) m (h.eval z).trace ((follow g x n h).out.eval z).trace := by
  induction n generalizing h with
  | zero => exact ⟨prev,0,Nat.le_refl _,.done (completed prev nn final)⟩
  | succ n ih =>
    rw [follow] at valid final ⊢
    cases eq : winner g h x with
    | none =>
      rw [eq] at final
      exact ⟨prev,0,Nat.zero_le _,.done (completed prev nn final)⟩
    | some a =>
      rw [eq] at valid final
      simp only [rows,List.flatMap_append,weak,List.forall_mem_append] at valid
      have localRows : weak (rows x (checks g h x)) z := valid.1
      have b := block prev nn localRows eq
      obtain ⟨done,m,small,path⟩ := ih (next_legal prev localRows eq).1 valid.2 final
      refine ⟨done,m+1,Nat.succ_le_succ small,.step b ?_ path⟩
      rw [trace_step]
      exact Equal.refl _

theorem Limit.path (lim : Limit g x z) (conn : Connected g.input.G) :
    Legal g (record g x).out z ∧
    ∃ m ≤ 2*g.input.G.n, Flow.Path (g.atFee z) m [] (history g x z).trace := by
  obtain ⟨hx,hz,rowsOk⟩ := lim
  have valid : Along x z (Legal g init) := by
    intro t lo hi
    refine ⟨?_,by intro _ he;contradiction,inv_start _,by intro _ he;contradiction⟩
    unfold mix
    have := Rat.mul_nonneg (show 0 ≤ 1-t by grind) hz
    have := Rat.mul_nonneg (Rat.le_of_lt lo) hx
    grind
  have all : Final g (record g x).out := by
    intro v hv
    change (history g x x).color v = (history g x x).color g.input.root
    rw [sample g hx]
    exact joined (i := g.atFee x) (Purchase.connected conn _ _ _) (run_spec _).2.1 v hv
  obtain ⟨done,path⟩ := limiting_path _ valid hz rowsOk all
  exact ⟨closed_legal done hz,path⟩

theorem Limit.equal (lim : Limit g x z) (conn : Connected g.input.G) :
    Flow.Equal (history g x z).trace (run (g.atFee z)).trace := by
  obtain ⟨_,_,lhs⟩ := (lim.path conn).2
  obtain ⟨_,rhs⟩ := Augment.ordinary_path (i := g.atFee z) (Purchase.connected conn _ _ _)
  exact lhs.unique rhs (Equal.refl _)

end KMST.Moving
