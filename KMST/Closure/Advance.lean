import KMST.Closure.Destination

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! After one legal insertion every troublesome leaf and every
conflicting hierarchy node contains the newly added vertex. -/
namespace KMST.Closure
open Growth

variable {G : Graph} {F : Tree} {xs : List Nat} {a v y : Nat} {e : Edge}

theorem Gate.gain (g : Gate F xs y e a v) (P : Edge → Bool) :
    (restrict F (mark xs)).edges.countP P + (if P e then 1 else 0) ≤
      (restrict F (mark (v::xs))).edges.countP P := by
  have out : internal (mark xs) e = false :=
    Bool.eq_false_iff.mpr (fun h => g.fresh (mark_mem.mp (g.ends.inside.mp h).2))
  have hit : internal (mark (v::xs)) e = true := g.ends.inside.mpr
    ⟨mark_mem.mpr (List.mem_cons_of_mem _ g.old),mark_mem.mpr List.mem_cons_self⟩
  simp only [restrict,List.countP_filter]
  rw [(List.perm_cons_erase g.edge).countP_eq _,(List.perm_cons_erase g.edge).countP_eq
    (fun f => P f && internal (mark (v::xs)) f)]
  simp only [List.countP_cons,out,hit,Bool.and_false,Bool.and_true,Bool.false_eq_true,if_false,
    Nat.add_zero]
  apply Nat.add_le_add_right
  apply count_mono
  intro f _ yes
  simp [internal] at yes ⊢
  exact ⟨yes.1,Or.inr yes.2.1,Or.inr yes.2.2⟩

theorem Gate.joined (g : Gate F xs y e a v) (tree : Unordered G F)
    (j : Joined F (mark xs)) : Joined F (mark (v::xs)) := by
  have gain := g.gain (fun _ => true)
  simp only [List.countP_true,if_true,restrict,← List.countP_eq_length_filter] at gain
  have inc : F.vertices.countP (mark (v::xs)) = F.vertices.countP (mark xs) + 1 := by
    have hv := (g.ends.both (A := fun w => w ∈ F.vertices) (tree.ends e g.edge).1
      (tree.ends e g.edge).2).2
    have eq : mark (v::xs) = fun x => mark xs x || (x == v) := by
      funext x
      rw [Bool.eq_iff_iff];simp [or_comm]
    have dis : Apart (mark xs) (fun x => x == v) := by
      intro x hx eq
      exact g.fresh (eq_of_beq eq ▸ mark_mem.mp hx)
    rw [eq]
    have := count_union dis F.vertices id
    simp only [id_eq] at this
    rw [this,← List.count_eq_countP,tree.distinct.count,if_pos hv]
  unfold Joined at j ⊢; omega

namespace Gap
variable {p : Gap} {last : Nat} {c q : Site}

theorem Current.inPart (cur : p.Current xs last) (h : p.Valid G)
    {w : Nat} (hw : w ∈ xs) : w ∈ (p.part xs).vertices :=
  List.mem_filter.mpr ⟨cur.sub h hw,mark_mem.mpr hw⟩

theorem Current.boundary (cur : p.Current xs last) (h : p.Valid G)
    (hit : Hits q xs) (away : Avoids q p.Z) : 0 < boundary q (p.part xs).edges := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil p.Z h.ne
  obtain ⟨w,hw,yes⟩ := hit
  exact degree_pos (S := q.side) (cur.tree h) (cur.inPart h hw) (cur.inPart h (cur.keep hr))
    (by rw [yes,away _ hr];decide)

theorem Step.region (s : p.Step xs y e a v) (h : p.Valid G) (cur : p.Current xs last)
    (more : xs.length < p.large.vertices.length) {S : Mask} (j : Joined p.F S)
    (sy : S y = true) (hit : ∃ x ∈ xs, S x = true) : S v = true := by
  obtain ⟨x,hx,sx⟩ := hit
  exact (s.gate.region h.tree (cur.sub h) cur.joined
    (h.right.vertices.subset (s.goal.destination h cur more).1) j sy hx sx).2

theorem Step.conflict (s : p.Step xs y e a v) (h : p.Valid G) (cur : p.Current xs last)
    (more : xs.length < p.large.vertices.length) (hc : c ∈ p.H)
    (new : p.Conflict (v::xs) c) : c.side v = true := by
  obtain ⟨⟨w,hw,cw⟩,u,hu,cu⟩ := new
  rcases List.mem_cons.mp hw with rfl|hw
  · exact cw
  have hit : Hits c xs := ⟨w,hw,cw⟩
  by_cases old : p.Exposed xs u
  · exact s.region h cur more (h.fam.2 _ hc) (s.goal.focus c hc ⟨hit,u,old,cu⟩) hit
  have omitted : ∃ d ∈ p.D, d.side u = true ∧ Avoids d xs :=
    Classical.byContradiction (fun no => old (exposed_iff.mpr ⟨hu.valid,
      fun mem => hu.missing (List.mem_cons_of_mem _ mem),no⟩))
  obtain ⟨d,hd,du,away⟩ := omitted
  obtain ⟨b,hb,db⟩ := hu.uncovered d hd du
  have dv : d.side v = true := by
    rcases List.mem_cons.mp hb with rfl|hb
    · exact db
    · rw [away b hb] at db;contradiction
  rcases h.fam.1 d (h.sub hd) c hc with dc|cd|dis
  · exact dc _ dv
  · have := cd _ cw
    rw [away _ hw] at this;contradiction
  · exact False.elim (dis u du cu)

theorem Step.leaf (s : p.Step xs y e a v) (h : p.Valid G) (cur : p.Current xs last)
    (hq : q ∈ p.D) (new : p.Leaf (v::xs) q) :
    q.side v = true ∧ p.AtEntry (v::xs) q := by
  obtain ⟨away,one⟩ := new
  by_cases hit : Hits q xs
  · have gain : boundary q (p.part xs).edges + (if crosses e q then 1 else 0) ≤
        boundary q (p.part (v::xs)).edges := s.gate.gain (fun f => crosses f q)
    have pos := cur.boundary h hit away
    have old : p.Leaf xs q := ⟨away,by omega⟩
    have eq : q.side a = q.side v := by
      apply Classical.byContradiction
      intro bad
      have yes : crosses e q = true := decide_eq_true (s.gate.ends.diff.mpr bad)
      rw [yes,if_pos rfl] at gain;omega
    have yes : q.side v = true := eq ▸ s.leaves q hq old
    obtain ⟨ys,t,P,sub,dis,add,goal,j,pt,⟨w,hw,pw⟩,incl⟩ := (cur.leaves _ hq old).2
    refine ⟨yes,ys,t,P,List.Subset.trans sub (by simp),dis,?_,goal,j,pt,
      ⟨_,List.mem_cons_of_mem _ hw,pw⟩,?_⟩
    · exact List.forall_mem_cons.mpr ⟨fun _ => yes,add⟩
    · exact List.forall_mem_cons.mpr ⟨fun _ => yes,incl⟩
  · have dis : Avoids q xs := fun x hx => Bool.eq_false_iff.mpr (fun yes => hit ⟨_,hx,yes⟩)
    have yes : q.side v = true := by
      obtain ⟨f,hf,diff⟩ := boundary_pos.mp (show 0 < boundary q (p.part (v::xs)).edges by omega)
      obtain ⟨fa,fb⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hf).2
      apply Classical.byContradiction
      intro no
      have all : Avoids q (v::xs) := List.forall_mem_cons.mpr ⟨Bool.eq_false_iff.mpr no,dis⟩
      exact diff ((all _ (mark_mem.mp fa)).trans (all _ (mark_mem.mp fb)).symm)
    refine ⟨yes,xs,y,far p.F e v,by simp,dis,?_,s.goal,
      (s.gate.cut h.tree).joined h.tree s.gate.edge,by simp [far,s.gate.toward],
      ⟨v,List.mem_cons_self,by simp [far]⟩,?_⟩
    · exact List.forall_mem_cons.mpr ⟨fun _ => yes,fun _ hx no => False.elim (no hx)⟩
    · intro w hw bad
      rcases List.mem_cons.mp hw with rfl|hw
      · exact yes
      rw [s.gate.before h.tree (cur.sub h) cur.joined _ hw] at bad
      contradiction

theorem Step.next (s : p.Step xs y e a v) (h : p.Valid G) (cur : p.Current xs last)
    (more : xs.length < p.large.vertices.length) : p.Current (v::xs) v := by
  have inside := s.region h cur more (closed h.tree h.right).joined
    (mark_mem.mpr (s.goal.destination h cur more).1)
    ⟨_,cur.lastMem,mark_mem.mpr (cur.inside cur.lastMem)⟩
  exact ⟨List.nodup_cons.mpr ⟨s.gate.fresh,cur.distinct⟩,
    List.cons_subset.mpr ⟨mark_mem.mp inside,cur.inside⟩,List.Subset.trans cur.keep (by simp),
    s.gate.joined h.tree cur.joined,List.mem_cons_self,fun _ hq => s.leaf h cur hq,
    fun _ hc => s.conflict h cur more hc⟩

end Gap
end KMST.Closure
