import KMST.Closure.Gap

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Justification for reusing the destination from a leaf's first
entry. A newly exposed vertex in the smallest conflicting node would
force a smaller conflict unless that node already had an exposure. -/
namespace KMST.Closure
open Growth

structure Smallest (H : List Site) (P : Site → Prop) (c : Site) : Prop where
  mem : c ∈ H
  holds : P c
  least : ∀ d ∈ H, P d → Sub c.side d.side

theorem smallest {H : List Site} {P : Site → Prop} {u : Nat} (lam : Laminar H)
    (chain : ∀ c ∈ H, P c → c.side u = true) (someP : ∃ c ∈ H, P c) :
    ∃ c, Smallest H P c := by
  induction H with
  | nil => simp at someP
  | cons c cs ih =>
    have sub : cs ⊆ c::cs := by simp
    by_cases any : ∃ d ∈ cs, P d
    · obtain ⟨d,hd,pd,least⟩ := ih (lam.sublist sub) (fun e he => chain e (sub he)) any
      by_cases pc : P c
      · rcases lam _ List.mem_cons_self _ (sub hd) with cd|dc|dis
        · refine ⟨c,List.mem_cons_self,pc,List.forall_mem_cons.mpr ⟨fun _ => Sub.refl _,?_⟩⟩
          exact fun e he pe => cd.trans (least e he pe)
        · exact ⟨d,sub hd,pd,List.forall_mem_cons.mpr ⟨fun _ => dc,least⟩⟩
        · exact False.elim (dis _ (chain _ List.mem_cons_self pc) (chain _ (sub hd) pd))
      · exact ⟨d,sub hd,pd,List.forall_mem_cons.mpr ⟨fun p => False.elim (pc p),least⟩⟩
    · have eq : ∀ d ∈ c::cs, P d → d = c := by
        intro d hd pd
        exact (List.mem_cons.mp hd).resolve_right (fun h => any ⟨_,h,pd⟩)
      obtain ⟨d,hd,pd⟩ := someP
      refine ⟨c,List.mem_cons_self,eq d hd pd ▸ pd,?_⟩
      intro d hd pd; rw [eq d hd pd]; exact Sub.refl _

namespace Gap

variable {p : Gap} {G : Graph} {xs ys : List Nat} {q X : Site} {last y : Nat}

theorem exposed_before (h : p.Valid G) (min : Smallest p.H (p.Conflict xs) X)
    (sub : ys ⊆ xs) (old : Hits X ys) : p.Conflict ys X := by
  obtain ⟨v,hv,hit⟩ := min.holds.2
  refine ⟨old,v,?_,hit⟩
  apply exposed_iff.mpr
  refine ⟨hv.valid,fun mem => hv.missing (sub mem),?_⟩
  rintro ⟨d,hd,inside,dis⟩
  have bad : p.Conflict xs d := ⟨hv.uncovered _ hd inside,v,hv,inside⟩
  have incl := min.least _ (h.sub hd) bad
  obtain ⟨w,hw,yes⟩ := old
  have := incl w yes
  rw [dis w hw] at this;contradiction

theorem reuse (h : p.Valid G) (hq : q ∈ p.D) (sub : ys ⊆ xs)
    (away : Avoids q ys) (added : ∀ v ∈ xs, v ∉ ys → q.side v = true)
    (old : p.Goal ys y) (outside : ∀ X, Smallest p.H (p.Conflict xs) X → Hits X ys)
    (cur : p.Current xs last) : p.Goal xs y := by
  have still (exp : p.Exposed ys y) : p.Exposed xs y := by
    apply exp.later sub
    intro mem
    obtain ⟨v,hv,hit⟩ := exp.uncovered _ hq (added y mem exp.missing)
    rw [away _ hv] at hit;contradiction
  by_cases any : ∃ v, p.Exposed xs v
  · have top : p.Conflict xs whole :=
      ⟨⟨_,cur.lastMem,rfl⟩,by obtain ⟨v,hv⟩ := any;exact ⟨v,hv,rfl⟩⟩
    obtain ⟨X,min⟩ := smallest h.fam.1 cur.conflicts ⟨whole,h.full,top⟩
    have prev := exposed_before h min sub (outside X min)
    have exp : p.Exposed ys y := by
      rcases old.aim with exp|⟨none,_⟩
      · exact exp
      · obtain ⟨w,hw,_⟩ := prev.2
        exact False.elim (none ⟨_,hw⟩)
    exact ⟨Or.inl (still exp),fun d hd trouble =>
      min.least d hd trouble _ (old.focus _ min.mem prev)⟩
  · refine ⟨Or.inr ⟨any,?_⟩,?_⟩
    · rcases old.aim with exp|⟨_,eq⟩
      · exact False.elim (any ⟨_,still exp⟩)
      · exact eq
    · rintro c hc ⟨_,v,hv,_⟩
      exact False.elim (any ⟨_,hv⟩)

theorem goal_exists (h : p.Valid G) (cur : p.Current xs last) : ∃ y, p.Goal xs y := by
  by_cases any : ∃ v, p.Exposed xs v
  · obtain ⟨v,hv⟩ := any
    have top : p.Conflict xs whole := ⟨⟨_,cur.lastMem,rfl⟩,v,hv,rfl⟩
    obtain ⟨X,min⟩ := smallest h.fam.1 cur.conflicts ⟨whole,h.full,top⟩
    obtain ⟨y,hy,hit⟩ := min.holds.2
    exact ⟨_,Or.inl hy,fun _ hd trouble => min.least _ hd trouble _ hit⟩
  · refine ⟨p.z,Or.inr ⟨any,rfl⟩,?_⟩
    rintro c _ ⟨_,v,hv,_⟩
    exact False.elim (any ⟨_,hv⟩)

theorem to_goal (h : p.Valid G) (cur : p.Current xs last)
    (more : xs.length < p.large.vertices.length) (g : p.Goal xs y) :
    ∃ e a v, Gate p.F xs y e a v := by
  obtain ⟨hy,miss⟩ := g.destination h cur more
  exact gate_exists h.tree (cur.sub h) (List.ne_nil_of_mem cur.lastMem)
    (h.right.vertices.subset hy) miss

theorem depart_leaf (h : p.Valid G) (cur : p.Current xs last)
    (more : xs.length < p.large.vertices.length) (hq : q ∈ p.D) (leaf : p.Leaf xs q) :
    ∃ y e a v, p.Goal xs y ∧ Gate p.F xs y e a v ∧ q.side a = true := by
  obtain ⟨ys,y,S,sub,away,added,old,j,sy,⟨w,hw,sw⟩,within⟩ := (cur.leaves q hq leaf).2
  by_cases prev : ∀ X, Smallest p.H (p.Conflict xs) X → Hits X ys
  · have g := reuse h hq sub away added old prev cur
    obtain ⟨e,a,v,gate⟩ := to_goal h cur more g
    have valid := h.right.vertices.subset (g.destination h cur more).1
    have sa := (gate.region h.tree (cur.sub h) cur.joined valid j sy hw sw).1
    exact ⟨_,_,_,_,g,gate,within _ gate.old sa⟩
  · obtain ⟨X,bad⟩ := Classical.not_forall.mp prev
    obtain ⟨min,none⟩ := not_imp.mp bad
    obtain ⟨t,g⟩ := goal_exists h cur
    obtain ⟨e,a,v,gate⟩ := to_goal h cur more g
    have valid := h.right.vertices.subset (g.destination h cur more).1
    obtain ⟨u,hu,xu⟩ := min.holds.1
    have xa := (gate.region h.tree (cur.sub h) cur.joined valid (h.fam.2 _ min.mem)
      (g.focus _ min.mem min.holds) hu xu).1
    exact ⟨_,_,_,_,g,gate,added _ gate.old (fun mem => none ⟨_,mem,xa⟩)⟩

structure Step (p : Gap) (xs : List Nat) (y : Nat) (e : Edge) (a v : Nat) : Prop where
  goal : p.Goal xs y
  gate : Gate p.F xs y e a v
  leaves : ∀ q ∈ p.D, p.Leaf xs q → q.side a = true

theorem step_exists (h : p.Valid G) (cur : p.Current xs last)
    (more : xs.length < p.large.vertices.length) : ∃ y e a v, p.Step xs y e a v := by
  by_cases someL : ∃ q ∈ p.D, p.Leaf xs q
  · obtain ⟨q,min⟩ := smallest h.permissions.1 (u := last)
      (fun q hq leaf => (cur.leaves q hq leaf).1) someL
    obtain ⟨y,e,a,v,g,gate,hit⟩ := depart_leaf h cur more min.mem min.holds
    exact ⟨_,_,_,_,g,gate,fun d hd leaf => min.least d hd leaf _ hit⟩
  · obtain ⟨y,g⟩ := goal_exists h cur
    obtain ⟨e,a,v,gate⟩ := to_goal h cur more g
    exact ⟨_,_,_,_,g,gate,fun q hq leaf => False.elim (someL ⟨_,hq,leaf⟩)⟩

end Gap
end KMST.Closure
