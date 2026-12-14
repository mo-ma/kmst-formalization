import KMST.PrizeFlow.Frames

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth Support

def rebuild (i : Input) (E : Set) (v : Nat) (xs : List Frame) (ys : List History.View) :=
  List.zipWith (fun (x : Frame) y => Frame.mk (x.band.join i E) (y.fresh v)) xs ys

def revise (i : Input) (s : Cash) (E : Set) (r : Row) (v : Nat) : Row where
  frames := rebuild i E v r.frames (operation i s E r).views
  reps := v :: keep s E r.reps
  prior := r.prior

variable {i : Input} {s shadow : Cash} {bs : List Band} {r : Row} {E : Set}
  {v u : Nat} {x : Frame} {b : Rat} {ys : List History.View}

theorem rebuild_spec (i : Input) (v : Nat) {xs : List Frame}
    (eq : ys.map History.View.base = xs.map (Frame.stage E)) :
    let zs := rebuild i E v xs ys
    zs.map Frame.band = xs.map (fun a => a.band.join i E) ∧
    zs.map Frame.reps = ys.map (History.View.fresh v) ∧
    (∀ z ∈ zs, ∃ a ∈ xs, ∃ y ∈ ys, y.base = a.stage E ∧
      z = ⟨a.band.join i E,y.fresh v⟩) ∧
    ∀ u, total (fun z => if u ∈ z.reps then z.band.width else 0) zs = History.revised ys v u := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,rfl,by simp [rebuild],fun _ => rfl⟩
    | cons => contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj eq
      obtain ⟨bands,reps,each,times⟩ := ih tail
      have front : rebuild i E v (a::xs) (y::ys) =
          ⟨a.band.join i E,y.fresh v⟩ :: rebuild i E v xs ys := rfl
      rw [front]
      refine ⟨by rw [List.map_cons,List.map_cons,bands],
        by rw [List.map_cons,List.map_cons,reps],?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨_,List.mem_cons_self,_,List.mem_cons_self,head,rfl⟩
        obtain ⟨c,hc,d,hd,base,hit⟩ := each _ hz
        exact ⟨_,List.mem_cons_of_mem _ hc,_,List.mem_cons_of_mem _ hd,base,hit⟩
      · intro u
        rw [total,times]
        simp only [History.revised,History.held,total,head,Frame.stage,Band.join]

theorem views_eq (i : Input) (s : Cash) (E : Set) (r : Row) :
    (operation i s E r).views.map History.View.base = r.frames.map (Frame.stage E) :=
  History.base_eq _

theorem revised_time (i : Input) (s : Cash) (E : Set) (r : Row) (v u : Nat) :
    (revise i s E r v).time u = History.revised (operation i s E r).views v u :=
  (rebuild_spec i v (views_eq i s E r)).2.2.2 u

theorem Aligned.id_hit (ok : Aligned i s bs r) (chain : Chain i s shadow bs)
    (leg : (operation i s E r).Legal) (hv : v ∈ (operation i s E r).ids) :
    v ∈ i.vertices ∧ hit s E v = true := by
  refine ⟨(List.mem_filter.mp hv).1,?_⟩
  rcases (leg.cover v).mp hv with live|⟨a,ha,involved⟩
  · exact (List.mem_filter.mp live).2
  have mem := History.Operation.source ha
  obtain ⟨f,hf,base⟩ := List.mem_map.mp mem
  rw [← base] at involved
  exact (chain.past _ (ok.mem hf)).hit (List.mem_filter.mp involved).2

theorem Aligned.forced (ok : Aligned i s bs r)
    {d : Weight Nat} (hd : d ∈ (operation i s E r).children b)
    (h : PrizeFlow.reaches i s E = true) : d.item = i.root := by
  rw [History.Operation.children,ok.reaches,h,if_pos rfl] at hd
  have eq := List.mem_singleton.mp hd
  subst d;rfl

theorem Aligned.revise (ok : Aligned i s bs r) (chain : Chain i s shadow bs)
    (valid : E.valid i) (leg : (operation i s E r).Legal)
    (lo : 0 < b) (hi : b ≤ 1) {d : Weight Nat} (hd : d ∈ (operation i s E r).children b) :
    Aligned i (merge i s E (b * D i bs E)) (bs.map (Band.join i E))
      (PrizeFlow.revise i s E r d.item) := by
  let v := d.item
  have hv := (leg.law lo hi).2.2 _ hd
  have mem := ok.id_hit chain leg hv
  have forced := ok.forced hd
  have hD := leg.progress
  rw [ok.drop] at hD
  have pos := Rat.mul_pos lo hD
  obtain ⟨order,all,_⟩ := leg.history hv
  obtain ⟨bands,reps,each,_⟩ := rebuild_spec i v (views_eq i s E r)
  refine ⟨?_,?_,?_,?_,?_⟩
  · have curr := ok.now.merge valid (Rat.le_of_lt pos) (fun _ => mem) forced
    rw [survivors,ok.now.reg.bonus_live E pos,if_pos rfl] at curr
    exact curr
  · intro f hf
    obtain ⟨x,hx,y,hy,base,rfl⟩ := each _ hf
    have team := ok.past x hx
    have chosen : y.owner v ∈ i.vertices := by
      unfold History.View.owner;split
      · exact mem.1
      · have yes := leg.geometry.picked _ hy
        rw [base] at yes
        exact team.sub (List.mem_filter.mp yes).1
    have hitY : hit x.band.part E (y.owner v) = true := by
      have yes := (all _ hy).2.2
      rw [base] at yes;exact yes
    have need (h : PrizeFlow.reaches i x.band.part E = true) : y.owner v = i.root := by
      have e : v = i.root := forced ((chain.past _ (ok.mem hx)).hit h)
      rw [History.View.owner,e,base]
      exact if_pos h
    have mark := leg.geometry.picked _ hy
    rw [base] at mark
    obtain ⟨prior,touch⟩ := List.mem_filter.mp mark
    have alive := team.live_of_hit (E := E) prior touch (Rat.le_refl (a := 0))
    have new := team.merge valid (Rat.le_refl (a := 0)) (v := y.owner v)
      (fun _ => ⟨chosen,hitY⟩) need
    rw [survivors,alive,if_pos rfl] at new
    change Team _ _ (y.fresh v)
    rw [History.View.fresh,base]
    exact new
  · rw [PrizeFlow.revise];dsimp only
    rw [bands,← ok.bands,List.map_map];rfl
  · have pw := (List.pairwise_map (f := History.View.fresh v)
        (R := fun a b => b ⊆ a)).mpr order
    rw [← reps,List.pairwise_map] at pw
    exact pw
  · intro f hf
    obtain ⟨x,hx,y,hy,base,rfl⟩ := each _ hf
    exact List.cons_subset.mpr ⟨(all _ hy).2.1,by
      intro u hu
      obtain ⟨prev,no⟩ := keep_iff.mp hu
      apply List.mem_cons_of_mem
      rw [base]
      apply History.outside_iff.mpr
      refine ⟨ok.persist _ hx prev,?_⟩
      exact Bool.eq_false_iff.mpr (fun yes => Bool.false_ne_true
        (no.symm.trans ((chain.past _ (ok.mem hx)).hit yes)))⟩

theorem Regular.balance_merge (ok : Regular i s) (hv : hit s E v = true) (us : List Nat)
    (b : Rat) (u : Nat) :
    balance (PrizeFlow.merge i s E b) (v :: keep s E us) u =
      (if v = u then retained i s E b else 0) + balance s (keep s E us) u := by
  by_cases same : v = u
  · subst u
    have ht := ok.target_hit (j := i) E
    simp [balance,keep_iff,PrizeFlow.merge,hv,ht,Rat.add_zero]
  by_cases here : u ∈ keep s E us
  · have miss := (keep_iff.mp here).2
    simp [balance,PrizeFlow.merge,same,Ne.symm same,here,ok.hit_color,miss,Rat.zero_add]
  · simp [balance,same,Ne.symm same,here,Rat.zero_add]

theorem Aligned.account (ok : Aligned i s bs r) (chain : Chain i s shadow bs)
    (leg : (operation i s E r).Legal) (hv : v ∈ (operation i s E r).ids)
    (b : Rat) :
    PrizeFlow.account i (merge i s E (b * D i bs E)) (PrizeFlow.revise i s E r v) =
      (operation i s E r).account b v := by
  have yes := (ok.id_hit chain leg hv).2
  funext u
  change (if u = i.root then 0 else
    (PrizeFlow.revise i s E r v).time u + balance (merge i s E (b * D i bs E))
      (v :: keep s E r.reps) u) = (if u = i.root then 0 else
    History.revised (operation i s E r).views v u +
      (if v = u then (operation i s E r).leftover b else 0) + balance s (keep s E r.reps) u)
  rw [revised_time,ok.now.reg.balance_merge yes,ok.leftover leg,Rat.add_assoc]

theorem Chain.revise (ch : Chain i s shadow bs) (ok : Regular i s)
    (old : Regular i shadow) (valid : E.valid i) (b : Rat) :
    Chain i (merge i s E b) (merge i shadow E 0) (bs.map (Band.join i E)) := by
  refine ⟨?_,?_,?_,?_,?_,ch.follows.merge old ok _ _ _⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (ch.regular _ ha).merge valid Rat.le_refl
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact ch.pos a ha
  · apply List.pairwise_map.mpr
    exact ch.forward.imp_of_mem (fun ha hb h =>
      h.merge (ch.regular _ ha) (ch.regular _ hb) _ _ _)
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (ch.past _ ha).merge (ch.regular _ ha) ok _ _ _
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (ch.joins _ ha).merge old (ch.regular _ ha) _ _ _

end KMST.PrizeFlow
