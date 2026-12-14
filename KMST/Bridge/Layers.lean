import KMST.Bridge.Refine
import KMST.Growth.Upper
import KMST.Growth.Rates
import KMST.Interpolation

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Positive layers of the limit history. Inactive vertices are covered
by permissions disjoint from the active batch. This condition suffices
for both the original and the refined partitions. -/
namespace KMST.Bridge
open Growth Closure Param Search

def idle (j : Input) (s : State) : Mask := fun v => decide (s.color v ∉ activeIds j s)

structure Layer (i j : Input) (D : List Site) (s : State) : Prop where
  graph : j.G.n = i.G.n
  root : j.root = i.root
  fixed : j.fixed = i.fixed
  inv : Invariant j s
  live : batch j s ⊆ active i
  cover : ∀ v ∈ i.vertices, idle j s v = true →
    ∃ c ∈ D, c.side v = true ∧ Sub c.side (idle j s)

inductive Layers (i j : Input) (D : List Site) : Trace → Prop where
  | nil : Layers i j D []
  | add {t : Trace} {s : State} {d : Rat} (prev : Layers i j D t)
      (nonneg : 0 ≤ d) (ok : 0 < d → Layer i j D s) :
      Layers i j D (extend t (batch j s) d)

def charges (z : Rat) (b : Interval) :=
  b.leaders.map (fun v => ((b.eval z).group v,b.duration.eval z))

variable {i j : Input} {p : Form} {x z : Rat} {D : List Site} {b : Interval}

theorem charge_list (i : Input) (p : Form) (x z : Rat) :
    limitTrace i p x z = (record i p x).out.phases.flatMap (charges z) := by
  have aux (n : Nat) (h : History)
      (eq : realize h.trace z = h.phases.flatMap (charges z)) :
      realize (follow i p x n h).out.trace z =
        (follow i p x n h).out.phases.flatMap (charges z) := by
    induction n generalizing h with
    | zero => exact eq
    | succ n ih =>
      rw [follow]
      cases winner i p x h with
      | none => exact eq
      | some a =>
        apply ih
        rw [trace_step]
        simp only [extend,fire,advance,List.flatMap_cons,charges,team,sites,List.map_map,eq]
        rfl
  exact aux _ start rfl

theorem occurrence {r : Phase} (hr : r ∈ (run j).phases) :
    ∃ s a, Invariant j s ∧ r = current j s a := by
  have aux (s : State) (n : Nat) (ok : Invariant j s)
      (old : ∀ r ∈ s.phases, ∃ u a, Invariant j u ∧ r = current j u a) :
      ∀ r ∈ (iterate j n s).phases, ∃ u a, Invariant j u ∧ r = current j u a := by
    induction n generalizing s with
    | zero => exact old
    | succ n ih =>
      rw [iterate]
      cases eq : next j s with
      | none => exact old
      | some a =>
        exact ih _ (ok.stepInv eq) (List.forall_mem_cons.mpr ⟨⟨_,_,ok,rfl⟩,old⟩)
  exact aux initial _ (inv_start _) (by simp [initial]) r hr

theorem interval_covered (lim : Limiting i p x z) (conn : Connected i.G)
    (allow : inactive (point i p x) ⊆ D ∨ refined (point i p z) ⊆ D)
    (hb : b ∈ (record i p x).out.phases) :
    ∃ s, charges z b = (batch (point i p x) s).map (fun c => (c,b.duration.eval z)) ∧
      0 ≤ b.duration.eval z ∧ (0 < b.duration.eval z → Layer (point i p z) (point i p x) D s) := by
  let j := point i p x
  have mem : b.eval x ∈ (run j).phases := by
    unfold j
    rw [← at_sample i lim.1]
    exact List.mem_map.mpr ⟨_,hb,rfl⟩
  obtain ⟨s,a,inv,eq⟩ := occurrence mem
  have lab : b.label = s.color := congrArg Phase.label eq
  have ls : b.leaders = leaders j s := congrArg Phase.leaders eq
  have same : charges z b = (batch j s).map (fun c => (c,b.duration.eval z)) := by
    simp only [charges,batch,ls,List.map_map,Function.comp_def,Phase.group,Interval.eval,site,lab]
  have live {c : Site} (hc : c ∈ batch j s) : (c,b.duration.eval z) ∈ limitTrace i p x z := by
    rw [charge_list]
    refine List.mem_flatMap.mpr ⟨_,hb,?_⟩
    rw [same];exact List.mem_map.mpr ⟨_,hc,rfl⟩
  have root : site s j.root ∈ batch j s := List.mem_map.mpr ⟨_,root_leads _ _,rfl⟩
  have nn : Nonneg (limitTrace i p x z) := lim.final_legal.2.1.dual.positive
  refine ⟨s,same,nn _ (live root),?_⟩
  intro pos
  have actual : 0 < b.duration.eval x := by
    apply Classical.byContradiction
    intro no
    have bound := close_le (f := b.duration) (g := .constant 0) (z := z) x
      (by
        intro t lo hi
        have iff := ((lim.reproduce lo hi).2.2 b hb).1
        rw [eval_constant];grind)
    rw [eval_constant] at bound
    grind
  refine ⟨rfl,rfl,rfl,inv,?_,?_⟩
  · intro c hc
    exact transfer nn (limit_mass conn lim) (positive_iff.mpr ⟨_,live hc,pos⟩)
  intro v hv idleV
  have away : s.color v ∉ activeIds j s := of_decide_eq_true idleV
  have idleAt : (b.eval x).idle v = true := by
    apply idle_iff.mpr
    refine ⟨actual,?_⟩
    rw [eq]
    intro w hw col
    exact away (List.mem_map.mpr ⟨w,hw,col⟩)
  let c := (b.eval x).group v
  have hc : c ∈ inactive j := List.mem_flatMap.mpr
    ⟨_,mem,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,idleAt⟩,rfl⟩⟩
  have sub : Sub c.side (idle j s) := by
    intro w hit
    have col : b.label w = b.label v := eq_of_beq hit
    rw [lab] at col
    exact decide_eq_true (col.symm ▸ away)
  rcases allow with orig|common
  · exact ⟨_,orig hc,c.own,sub⟩
  · obtain ⟨d,hd,dv,inc⟩ := refine_member lim conn hc hv c.own
    exact ⟨_,common hd,dv,inc.trans sub⟩

theorem layers (lim : Limiting i p x z) (conn : Connected i.G)
    (allow : inactive (point i p x) ⊆ D ∨ refined (point i p z) ⊆ D) :
    Layers (point i p z) (point i p x) D (limitTrace i p x z) := by
  rw [charge_list]
  suffices ∀ bs : List Interval, bs ⊆ (record i p x).out.phases →
      Layers (point i p z) (point i p x) D (bs.flatMap (charges z)) from
    this _ (List.Subset.refl _)
  intro bs
  induction bs with
  | nil => exact fun _ => .nil
  | cons b bs ih =>
    intro sub
    obtain ⟨s,eq,nn,ok⟩ := interval_covered lim conn allow (sub List.mem_cons_self)
    rw [List.flatMap_cons,eq]
    exact .add (ih (List.cons_subset.mp sub).2) nn ok

end KMST.Bridge
