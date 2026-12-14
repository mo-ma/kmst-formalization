import KMST.PrizeFlow.Decide

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

/-! After a positive-length event the ancestor is the last negative
row. During a sequence of ties the ancestor stays fixed. Newly retired
or changed positive labels have been active at every earlier band. -/
namespace KMST.PrizeFlow
open Growth Support

variable {i : Input} {s shadow : Cash} {test : Test} {bs : List Band} {r y : Row}
  {d b : Rat} {v : Nat} {E : Set}

theorem Prepared.ordinary (pr : Prepared test i bs r) (ch : Chain i s shadow bs)
    (al : Aligned i s bs r) (nn : 0 ≤ d)
    (frames : y.frames = (pass i s d r).frames) (prior : y.prior = (pass i s d r).prior)
    (neg : 0 < d → test i r.prior r.labels = none) :
    Prepared test i (addBand s d bs) y := by
  have time (u : Nat) : y.time u = r.time u + if u ∈ r.reps then d else 0 := by
    rw [← pass_time i s r nn,Row.time,frames];rfl
  simp only [pass] at prior
  constructor
  · rw [prior]
    split
    · exact Or.inr ⟨_,neg (by assumption)⟩
    · exact pr.prior
  · rw [prior]
    split
    · exact al.labeling ch
    · exact pr.old
  · intro u hu pos ne
    by_cases mem : u ∈ r.reps
    · have past := al.always mem
      rw [addBand]
      split
      · exact List.forall_mem_append.mpr ⟨past,List.forall_mem_cons.mpr
          ⟨al.now.active.mpr ⟨_,mem,rfl⟩,by simp⟩⟩
      · exact past
    · have out : u ∉ y.reps := by
        intro hit
        rw [Row.labels,if_pos hit] at pos
        exact Rat.lt_irrefl pos
      have eq : y.labels u = r.labels u := by
        rw [Row.labels,if_neg out,Row.labels,if_neg mem,time,if_neg mem,Rat.add_zero]
      rw [eq] at pos ne
      by_cases gt : 0 < d
      · rw [if_pos gt] at prior
        exact False.elim (ne (congrFun prior u))
      · rw [if_neg gt] at prior
        rw [prior] at ne
        rw [addBand,if_neg gt]
        exact pr.changed u hu pos ne

theorem Regular.retro (ok : Regular i s) (valid : E.valid i)
    (has : 0 < ((team i s).filter (hit s E)).length)
    (good : s.color v ∈ team i s ∨ hit s E v = true) :
    (PrizeFlow.merge i s E 0).color v ∈ team i (PrizeFlow.merge i s E 0) := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _
    (List.ne_nil_of_length_pos has)
  obtain ⟨mem,yes⟩ := List.mem_filter.mp hu
  have active := ok.team_self.live_of_hit mem yes (Rat.le_refl (a := 0))
  rw [(ok.team_merge valid Rat.le_refl).mem_iff,survivors,if_pos active]
  cases hv : hit s E v with
  | true =>
    have eq : (PrizeFlow.merge i s E 0).color v = target i s E := if_pos hv
    rw [eq];exact List.mem_cons_self
  | false =>
    have eq : (PrizeFlow.merge i s E 0).color v = s.color v := if_neg (by simp [hv])
    rw [eq]
    exact List.mem_cons_of_mem _ (keep_iff.mpr
      ⟨good.resolve_right (by simp [hv]),(ok.hit_color _ _).trans hv⟩)

theorem Prepared.purchase (pr : Prepared test i bs r) (ch : Chain i s shadow bs)
    (al : Aligned i s bs r) (valid : E.valid i) (active : Joined i bs E)
    (leg : (operation i s E r).Legal) (lo : 0 < b) (hi : b ≤ 1)
    {c : Weight Nat} (hc : c ∈ (operation i s E r).children b) :
    Prepared test i (bs.map (Band.join i E)) (revise i s E r c.item) := by
  refine ⟨pr.prior,pr.old,?_⟩
  intro u hu pos ne
  let y := revise i s E r c.item
  have outside : u ∉ y.reps := by
    intro mem
    change 0 < y.labels u at pos
    rw [Row.labels,if_pos mem] at pos
    exact Rat.lt_irrefl pos
  intro x hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  apply (ch.regular _ hf).retro valid (active f hf)
  by_cases involved : u ∈ (operation i s E r).ids
  · have mem := hf
    rw [← al.bands] at mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    have inPast : a.stage E ∈ (operation i s E r).views.map History.View.base := by
      rw [views_eq];exact List.mem_map.mpr ⟨_,ha,rfl⟩
    obtain ⟨view,hv,eq⟩ := List.mem_map.mp inPast
    have seen := leg.active involved _ hv
    rw [eq] at seen
    exact seen.imp_left (fun h => (al.past _ ha).active.mpr ⟨_,h,rfl⟩)
  by_cases live : u ∈ r.reps
  · exact Or.inl (al.always live _ hf)
  have eq : y.labels u = r.labels u := by
    rw [Row.labels,if_neg outside,Row.labels,if_neg live]
    exact (revised_time _ _ _ _ _ _).trans
      ((leg.no_change lo hi hc involved).symm.trans (old_time _ _ _ _ _))
  change 0 < y.labels u at pos
  change r.prior u ≠ y.labels u at ne
  rw [eq] at pos ne
  exact Or.inl (pr.changed u hu pos ne _ hf)

end KMST.PrizeFlow
