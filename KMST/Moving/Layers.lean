import KMST.Moving.Shape

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Moving
open Growth Closure Param Search Bridge
variable {g : Segment} {x z : Rat} {D : List Site} {b : Interval}

theorem charge_list (g : Segment) (x z : Rat) :
    (history g x z).trace = (record g x).out.body.phases.flatMap (charges z) := by
  have aux (n : Nat) (h : Draft)
      (eq : (h.eval z).trace = h.body.phases.flatMap (charges z)) :
      ((follow g x n h).out.eval z).trace =
        (follow g x n h).out.body.phases.flatMap (charges z) := by
    induction n generalizing h with
    | zero => exact eq
    | succ n ih =>
      rw [follow]
      cases winner g h x with
      | none => exact eq
      | some a =>
        apply ih
        rw [trace_step]
        simp only [extend,advance,Param.advance,List.flatMap_cons,charges,group,sites,List.map_map,eq]
        rfl
  exact aux _ init rfl

theorem interval_covered (lim : Limit g x z) (conn : Connected g.input.G)
    (allow : inactive (g.atFee x) ⊆ D ∨ refined (g.atFee z) ⊆ D)
    (hb : b ∈ (record g x).out.body.phases) :
    ∃ s, charges z b = (batch (g.atFee x) s).map (fun c => (c,b.duration.eval z)) ∧
      0 ≤ b.duration.eval z ∧ (0 < b.duration.eval z → Layer (g.atFee z) (g.atFee x) D s) := by
  let j := g.atFee x
  have mem : b.eval x ∈ (run j).phases := by
    unfold j
    rw [← sample g lim.1]
    exact List.mem_map.mpr ⟨_,hb,rfl⟩
  obtain ⟨s,a,inv,eq⟩ := occurrence mem
  have lab : b.label = s.color := congrArg Phase.label eq
  have ls : b.leaders = leaders j s := congrArg Phase.leaders eq
  have same : charges z b = (batch j s).map (fun c => (c,b.duration.eval z)) := by
    simp only [charges,batch,ls,List.map_map,Function.comp_def,Phase.group,Interval.eval,site,lab]
  have live {c : Site} (hc : c ∈ batch j s) : (c,b.duration.eval z) ∈ (history g x z).trace := by
    rw [charge_list]
    refine List.mem_flatMap.mpr ⟨_,hb,?_⟩
    rw [same];exact List.mem_map.mpr ⟨_,hc,rfl⟩
  have root : site s j.root ∈ batch j s := List.mem_map.mpr ⟨_,root_leads _ _,rfl⟩
  have nn : Nonneg ((history g x z).trace) := (lim.path conn).1.2.2.1.dual.positive
  refine ⟨s,same,nn _ (live root),?_⟩
  intro pos
  have actual : 0 < b.duration.eval x := by
    apply Classical.byContradiction
    intro no
    have bound := close_le (f := b.duration) (g := .constant 0) (z := z) x
      (by
        intro t lo hi
        have iff := ((lim.reproduce lo hi).2 b hb).1
        rw [eval_constant];grind)
    rw [eval_constant] at bound
    grind
  refine ⟨rfl,rfl,rfl,inv,?_,?_⟩
  · intro c hc
    exact transfer nn (lim.equal conn) (positive_iff.mpr ⟨_,live hc,pos⟩)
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
  · obtain ⟨d,hd,dv,inc⟩ := refine_funded
      ((common_family lim conn).1.sublist (by simp [family]))
      (limiting_funded lim conn hc) (fun _ hu yes _ ha => limiting_inside lim conn hc hu yes ha)
      hv c.own
    exact ⟨_,common hd,dv,inc.trans sub⟩

theorem layers (lim : Limit g x z) (conn : Connected g.input.G)
    (allow : inactive (g.atFee x) ⊆ D ∨ refined (g.atFee z) ⊆ D) :
    Layers (g.atFee z) (g.atFee x) D ((history g x z).trace) := by
  rw [charge_list]
  suffices ∀ bs : List Interval, bs ⊆ (record g x).out.body.phases →
      Layers (g.atFee z) (g.atFee x) D (bs.flatMap (charges z)) from
    this _ (List.Subset.refl _)
  intro bs
  induction bs with
  | nil => exact fun _ => .nil
  | cons b bs ih =>
    intro sub
    obtain ⟨s,eq,nn,ok⟩ := interval_covered lim conn allow (sub List.mem_cons_self)
    rw [List.flatMap_cons,eq]
    exact .add (ih (List.cons_subset.mp sub).2) nn ok

end KMST.Moving
