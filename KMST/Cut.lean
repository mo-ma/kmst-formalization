import KMST.Encoding

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Undirected cuts of a constructed tree, including reversed input edges. -/
namespace KMST

variable {G : Graph} {vs : List Nat} {es : List Edge} {S : Nat → Bool}

theorem Edge.flip_flip (e : Edge) : e.flip.flip = e := rfl

theorem Graph.flip_mem {e : Edge} (he : e ∈ G.oriented) : e.flip ∈ G.oriented := by
  rcases List.mem_append.mp he with he | he
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact List.mem_append_left _ hf

theorem Builds.in_graph (b : Builds G vs es) : es ⊆ G.oriented := by
  induction b with
  | start => simp
  | attach _ he _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact he
    · exact ih h

theorem Builds.same_side (b : Builds G vs es)
    (closed : ∀ e ∈ es, S e.u = S e.v) : ∀ x ∈ vs, ∀ y ∈ vs, S x = S y := by
  induction b with
  | start => simp
  | @attach us fs e _ _ old _ ih =>
    have eq := closed e (by simp)
    have prev := ih (fun f hf => closed f (List.mem_cons_of_mem _ hf))
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · exact eq.symm.trans (prev _ old y hy)
    · exact (prev _ hx _ old).trans eq
    · exact prev _ hx _ hy

theorem Builds.crossing (b : Builds G vs es)
    {x y : Nat} (hx : x ∈ vs) (hy : y ∈ vs) (hne : S x ≠ S y) :
    ∃ e ∈ es, S e.u ≠ S e.v := by
  apply Classical.byContradiction
  intro h
  apply hne
  apply b.same_side _ _ hx _ hy
  intro e he
  exact Classical.byContradiction (fun hn => h ⟨e, he, hn⟩)

theorem edge_le_total {e : Edge} (he : e ∈ es) : e.weight ≤ total Edge.weight es := by
  induction es with
  | nil => contradiction
  | cons f fs ih =>
    rw [total]
    rcases List.mem_cons.mp he with rfl | h
    · have hn : 0 ≤ total Edge.weight fs := Tree.nonneg ⟨[],fs⟩
      grind
    · have := ih h
      have := f.nonneg
      grind

theorem Builds.outside (b : Builds G vs es) {seen : List Nat}
    (small : seen.length < vs.length) : ∃ v ∈ vs, v ∉ seen := by
  apply Classical.byContradiction
  intro h
  have sub : vs ⊆ seen := by
    intro x hx
    exact Classical.byContradiction (fun hn => h ⟨x, hx, hn⟩)
  exact Nat.not_le.mpr small (length_subset b.distinct sub)

theorem Feasible.spans {s : Tree} (h : Feasible G G.n s)
    {v : Nat} (hv : v < G.n) : v ∈ s.vertices := by
  apply Classical.byContradiction
  intro missing
  have sub : v :: s.vertices ⊆ List.range G.n := by
    intro x hx
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    · exact h.tree.valid _ hx
  have := length_subset (List.nodup_cons.mpr ⟨missing, h.tree.distinct⟩) sub
  rw [List.length_cons, List.length_range, h.quota] at this
  omega

/-- When the current set meets a larger comparator, the cut has an
outgoing edge of cost at most the comparator's entire cost. -/
theorem Builds.exit (b : Builds G vs es) {seen : List Nat} {r : Nat}
    (root : r ∈ vs) (hr : r ∈ seen) (small : seen.length < vs.length) :
    ∃ e ∈ G.oriented, e.u ∈ seen ∧ e.v ∉ seen ∧ e.weight ≤ total Edge.weight es := by
  obtain ⟨y, hy, out⟩ := b.outside small
  obtain ⟨e, he, cut⟩ := b.crossing (S := fun j => decide (j ∈ seen)) root hy
    (by simp [hr, out])
  have hin := b.in_graph he
  have bound := edge_le_total he
  by_cases h : e.u ∈ seen
  · exact ⟨e, hin, h, fun hv => cut (by simp [h, hv]), bound⟩
  · have hv : e.v ∈ seen := by
      apply Classical.byContradiction
      intro hn
      exact cut (by simp [h, hn])
    exact ⟨e.flip, Graph.flip_mem hin, hv, h, bound⟩

end KMST
