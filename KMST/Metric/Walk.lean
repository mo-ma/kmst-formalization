import KMST.Cut

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Walks use the two orientations of each original rational-cost edge.
Repeated vertices can be removed without increasing cost, even for zero
edges, parallel edges and loops. -/
namespace KMST

inductive Walk (G : Graph) : Nat → Nat → List Edge → Prop where
  | stay (v : Nat) : Walk G v v []
  | step {e : Edge} {v : Nat} {es : List Edge}
      (present : e ∈ G.oriented) (tail : Walk G e.v v es) :
      Walk G e.u v (e :: es)

variable {G : Graph} {u v w : Nat} {es fs : List Edge}

theorem Graph.oriented_bounds {e : Edge} (he : e ∈ G.oriented) : e.u < G.n ∧ e.v < G.n := by
  rcases List.mem_append.mp he with h | h
  · exact G.endpoints _ h
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact ⟨(G.endpoints f hf).2,(G.endpoints f hf).1⟩

theorem Walk.append (a : Walk G u v es) (b : Walk G v w fs) : Walk G u w (es ++ fs) := by
  induction a with
  | stay => exact b
  | step he _ ih => exact .step he (ih b)

theorem Walk.one {e : Edge} (he : e ∈ G.oriented) : Walk G e.u e.v [e] := .step he (.stay _)

theorem Walk.reverse (a : Walk G u v es) :
    ∃ fs, Walk G v u fs ∧ total Edge.weight fs = total Edge.weight es := by
  induction a with
  | stay v => exact ⟨[],.stay _,rfl⟩
  | @step e v es he _ ih =>
    obtain ⟨fs,fw,eq⟩ := ih
    refine ⟨_,fw.append (Walk.one (Graph.flip_mem he)),?_⟩
    rw [total_append,eq,total,total,total]
    change total Edge.weight es + (e.weight + 0) = _
    grind

theorem Walk.input (a : Walk G u v es) : es ⊆ G.oriented := by
  induction a with
  | stay => simp
  | step he _ ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl | h
    · exact he
    · exact ih h

theorem Walk.agree (a : Walk G u v es) (f : Nat → Bool)
    (h : ∀ e ∈ es, f e.u = f e.v) : f u = f v := by
  induction a with
  | stay => rfl
  | step _ _ ih =>
    obtain ⟨hh,ht⟩ := List.forall_mem_cons.mp h
    exact hh.trans (ih ht)

def Walk.nodes (v : Nat) (es : List Edge) := es.map Edge.u ++ [v]

theorem Walk.suffixFrom (a : Walk G u v es) (inside : w ∈ nodes v es) :
    ∃ fs, Walk G w v fs ∧ (nodes v fs).Sublist (nodes v es) ∧
      total Edge.weight fs ≤ total Edge.weight es := by
  induction a with
  | stay v =>
    have eq : w = v := by simpa [nodes] using inside
    subst w
    exact ⟨[],.stay _,.refl _,Rat.le_refl⟩
  | @step e v es he tail ih =>
    change w ∈ e.u :: nodes v es at inside
    rcases List.mem_cons.mp inside with rfl | h
    · exact ⟨_,.step he tail,.refl _,Rat.le_refl⟩
    · obtain ⟨fs,hw,sub,le⟩ := ih h
      refine ⟨fs,hw,sub.cons e.u,?_⟩
      rw [total]
      have := e.nonneg
      grind

theorem Walk.simplify (a : Walk G u v es) :
    ∃ fs, Walk G u v fs ∧ (nodes v fs).Nodup ∧ total Edge.weight fs ≤ total Edge.weight es := by
  induction a with
  | stay v => exact ⟨[], .stay _, by simp [nodes], Rat.le_refl⟩
  | @step e v es he _ ih =>
    obtain ⟨fs,hw,nd,le⟩ := ih
    by_cases dup : e.u ∈ nodes v fs
    · obtain ⟨gs,hg,sub,price⟩ := hw.suffixFrom dup
      refine ⟨gs,hg,sub.nodup nd,?_⟩
      rw [total]
      have := e.nonneg
      grind
    · refine ⟨e::fs, .step he hw,List.nodup_cons.mpr ⟨dup,nd⟩,?_⟩
      rw [total,total]
      grind

theorem Walk.shorten (a : Walk G u v es) (hv : v < G.n) :
    ∃ fs, Walk G u v fs ∧ fs.length ≤ G.n-1 ∧ total Edge.weight fs ≤ total Edge.weight es := by
  obtain ⟨fs,hw,nd,le⟩ := a.simplify
  have sub : nodes v fs ⊆ List.range G.n := by
    intro x hx
    apply List.mem_range.mpr
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact (Graph.oriented_bounds (hw.input he)).1
    · have : x = v := by simpa using h
      exact this.symm ▸ hv
  have len := length_subset nd sub
  simp only [nodes,List.length_append,List.length_map,List.length_cons,List.length_nil,
    List.length_range] at len
  exact ⟨fs,hw,by omega,le⟩

theorem Builds.walk {vs : List Nat} (b : Builds G vs es) (hu : u ∈ vs) (hv : v ∈ vs) :
    ∃ path, Walk G u v path := by
  induction b generalizing u v with
  | start =>
    simp at hu hv
    subst u v
    exact ⟨_,.stay _⟩
  | @attach vs es e _ he old _ ih =>
    rcases List.mem_cons.mp hu with rfl | hu <;> rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨_,.stay _⟩
    · obtain ⟨_,path⟩ := ih old hv
      exact ⟨_, .step (Graph.flip_mem he) path⟩
    · obtain ⟨_,path⟩ := ih hu old
      exact ⟨_,path.append (Walk.one he)⟩
    · exact ih hu hv

theorem Connected.walk (conn : Connected G) (hu : u < G.n) (hv : v < G.n) :
    ∃ path, Walk G u v path := by
  obtain ⟨t,h⟩ := conn
  exact h.tree.walk (h.spans hu) (h.spans hv)

end KMST
