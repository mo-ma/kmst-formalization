import KMST.Test.Stub

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

structure Shape (G : Graph) (v : Nat) (vs : List Nat) (es : List Edge) : Prop where
  fork : Fork v vs es
  nd : vs.Nodup
  valid : vs ⊆ List.range G.n
  inside : es ⊆ G.oriented

variable {G : Graph} {r v : Nat} {vs l s : List Nat} {es ls rs : List Edge} {e : Edge}
  {t : Tree} {q : Scale}

theorem children (forkL : Fork e.u l ls) (forkR : Fork e.v s rs)
    (tree : Shape G e.u (l ++ s) (e :: (ls ++ rs))) :
    Shape G e.u l ls ∧ Shape G e.v s rs ∧ e ∈ G.oriented := by
  obtain ⟨ndL,ndR,_⟩ := List.nodup_append.mp tree.nd
  obtain ⟨he,sub⟩ := List.cons_subset.mp tree.inside
  exact ⟨⟨forkL,ndL,fun _ h => tree.valid (List.mem_append_left _ h),
    fun _ h => sub (List.mem_append_left _ h)⟩,
    ⟨forkR,ndR,fun _ h => tree.valid (List.mem_append_right _ h),
    fun _ h => sub (List.mem_append_right _ h)⟩,he⟩

def Rearranges (r : Nat) (t : Tree) :=
  ∃ ws fs, Fork r ws fs ∧ ws.Perm t.vertices ∧ fs.Perm t.edges

theorem extend_fork (n : Nat) (es : List Edge) (arr : Rearranges r t) :
    Rearranges r (Metric.extendTree n es t) := by
  induction n generalizing es t with
  | zero => exact arr
  | succ n ih =>
    rw [Metric.extendTree]
    cases eq : es.find? (Metric.crosses t.vertices) with
    | none => exact arr
    | some e =>
      let a := Metric.orient t.vertices e
      have old : a.u ∈ t.vertices := by
        by_cases he : e.u ∈ t.vertices
        · simp [a,Metric.orient,he]
        · have cut := List.find?_some eq
          simpa [a,Metric.orient,Metric.crosses,he,Edge.flip] using cut
      obtain ⟨ws,fs,fork,vp,ep⟩ := arr
      obtain ⟨us,gs,join,vq,eq⟩ := fork.insert (e := a) (vp.symm.subset old)
      exact ih _ ⟨_,_,join,vq.trans (.cons _ vp),eq.trans (.cons _ ep)⟩

theorem rooted (b : Builds G t.vertices t.edges) (hr : r ∈ t.vertices) :
    ∃ vs es, Shape G r vs es ∧ t.vertices ⊆ vs ∧ total Edge.weight es ≤ t.cost := by
  have span : Metric.Spans [r] t.edges t.vertices := fun S root closed u hu =>
    (b.same_side closed _ hu _ hr).trans (root _ List.mem_cons_self)
  obtain ⟨new,sub,le⟩ := connect_spec (b.valid _ hr) b.in_graph span
  have arr : Rearranges r (connect r t.edges) :=
    extend_fork _ _ ⟨_,_,.leaf r,.refl _,.refl _⟩
  obtain ⟨ws,fs,fork,vp,ep⟩ := arr
  exact ⟨ws,fs,⟨fork,vp.nodup_iff.mpr new.distinct,fun _ h =>
    List.mem_range.mpr (new.valid _ (vp.subset h)),List.Subset.trans ep.subset new.in_graph⟩,
    List.Subset.trans sub vp.symm.subset,by rw [total_perm _ ep];exact le⟩

def due (q : Scale) (vs : List Nat) (es : List Edge) := adjusted q (vs.filter q.active) es

theorem due_join (q : Scale) (e : Edge) (l s : List Nat) (ls rs : List Edge) :
    due q (l ++ s) (e :: (ls ++ rs)) = e.weight + due q l ls + due q s rs := by
  simp only [due,adjusted,List.filter_append,total,total_append];grind

theorem Shape.labels (tree : Shape G v vs es) (q : Scale) : Labeled q G (vs.filter q.active) :=
  ⟨tree.nd.sublist List.filter_sublist,fun _ h =>
    ⟨List.mem_range.mp (tree.valid (List.mem_filter.mp h).1),(List.mem_filter.mp h).2⟩⟩

theorem Shape.due_le (tree : Shape G v vs es) (ok : q.Valid G)
    (sub : t.vertices ⊆ vs) (le : total Edge.weight es ≤ t.cost)
    {us : List Nat} (lab : Labeled q G us) (hit : us ⊆ t.vertices) :
    due q vs es ≤ t.cost - reward * total q.h us := by
  have all := tree.labels q
  have sums := subset_total (f := q.h) lab.nd all.nd
    (fun _ h => List.mem_filter.mpr ⟨sub (hit h),(lab.mem _ h).2⟩)
    (fun _ h _ => Rat.le_of_lt (all.each ok h).1)
  have pay := Rat.mul_le_mul_of_nonneg_left sums (Rat.le_of_lt reward_pos)
  exact (show ∀ x y a b : Rat, x ≤ y → a ≤ b → x-b ≤ y-a by intro x y a b;grind) _ _ _ _ le pay

end KMST.Test
