import KMST.Boost.Graph

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

theorem ends (tree : Builds G vs es) : ∀ e ∈ es, e.u ∈ vs ∧ e.v ∈ vs := by
  induction tree with
  | start => simp
  | attach _ _ old _ ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl|mem
    · exact ⟨List.mem_cons_of_mem _ old,List.mem_cons_self⟩
    · exact ⟨List.mem_cons_of_mem _ (ih _ mem).1,List.mem_cons_of_mem _ (ih _ mem).2⟩

theorem distinct_edges (tree : Builds G vs es) : es.Nodup := by
  induction tree with
  | start => simp
  | attach prev _ _ fresh ih =>
    exact List.nodup_cons.mpr ⟨fun mem => fresh (ends prev _ mem).2,ih⟩

/-- On a tree one can prescribe exactly which edges a cut crosses. -/
theorem prescribe (tree : Builds G vs es) (cut : Edge → Bool) :
    ∃ f : Nat → Bool, ∀ e ∈ es, (f e.u != f e.v) = cut e := by
  induction tree with
  | start => exact ⟨fun _ => false,by simp⟩
  | @attach vs es e prev _ old fresh ih =>
    obtain ⟨f,eq⟩ := ih
    let g := fun w => if w = e.v then xor (f e.u) (cut e) else f w
    have keep (w : Nat) (hw : w ∈ vs) : g w = f w :=
      if_neg (by intro h;rw [h] at hw;contradiction)
    refine ⟨g,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|mem
    · rw [keep _ old]
      simp only [g,if_true]
      cases f a.u <;> cases cut a <;> rfl
    · obtain ⟨l,r⟩ := ends prev _ mem
      rw [keep _ l,keep _ r,eq a mem]

def clipArc (P : List Edge) (a : Arc) : Arc :=
  {a with route := a.route.filter (fun e => decide (e ∈ P))}

theorem clip_valid (tree : Builds i.G O es) (paths : Connects i.root (terminals i O vs) P)
    (sub : P ⊆ es) (route : arc.route ⊆ es) (ok : arc.Valid i) :
    (clipArc P arc).Valid i := by
  obtain ⟨child,parent,reach⟩ := ok
  refine ⟨child,parent,?_⟩
  intro f dif
  change f arc.child ≠ f arc.parent at dif
  obtain ⟨g,sides⟩ := prescribe tree
    (fun e => if e ∈ P then false else (f e.u != f e.v))
  have uniform : ∀ e ∈ P, g e.u = g e.v := by
    intro e he
    have := sides e (sub he)
    simp [he] at this
    exact this
  have gc := paths g uniform _ (.inl child)
  have gp := paths g uniform _ (.inl parent)
  have diff : xor (f arc.child) (g arc.child) ≠ xor (f arc.parent) (g arc.parent) := by
    rw [gc,gp]
    cases g i.root <;> cases a : f arc.child <;> cases b : f arc.parent <;> grind
  obtain ⟨e,he,ne⟩ := reach (fun v => xor (f v) (g v)) diff
  have sd := sides e (route he)
  change xor (f e.u) (g e.u) ≠ xor (f e.v) (g e.v) at ne
  have both : e ∈ P ∧ f e.u ≠ f e.v := by
    split at sd <;> cases a : f e.u <;> cases b : f e.v <;>
      cases c : g e.u <;> cases d : g e.v <;> simp_all
  exact ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true both.1⟩,both.2⟩

theorem clipped (tree : Builds i.G O es) (paths : Connects i.root (terminals i O vs) P)
    (divided : es.Perm (P++Q)) (sk : Skeleton i es) : Nonempty (Skeleton i P) := by
  let inc := fun e => decide (e ∈ P)
  have sub : P ⊆ es := List.Subset.trans (List.subset_append_left _ _) divided.symm.subset
  have dis := (List.nodup_append.mp (divided.nodup_iff.mp (distinct_edges tree))).2.2
  refine ⟨sk.arcs.map (clipArc P),sk.extra.filter inc,?_,?_,?_⟩
  · intro a ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    have inside : w.route ⊆ es := fun e he => sk.disjoint.symm.subset
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨w,hw,he⟩))
    exact clip_valid tree paths sub inside (sk.valid w hw)
  · have f := (divided.symm.trans sk.disjoint).filter inc
    have l : P.filter inc = P := List.filter_eq_self.mpr (fun _ h => decide_eq_true h)
    have r : Q.filter inc = [] := List.filter_eq_nil_iff.mpr
      (fun e h eq => dis e (of_decide_eq_true eq) e h rfl)
    rw [List.filter_append,l,r,List.append_nil,List.filter_append,List.filter_flatMap] at f
    rw [List.flatMap_map]
    exact f
  · intro g away some
    obtain ⟨w,hw,a,b⟩ := sk.spans g away some
    exact ⟨_,List.mem_map.mpr ⟨_,hw,rfl⟩,a,b⟩

end KMST.Boost
