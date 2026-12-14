import KMST.Closure.Permission

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A computable fundamental cut. Delete an edge and grow the component
of its first endpoint. The remaining edge count bounds the number of
successful expansions and proves that the other endpoint is outside. -/
namespace KMST.Closure
open Growth

def flood : Nat → List Edge → List Nat → List Nat
  | 0, _, xs => xs
  | n+1, es, xs =>
    match es.find? (Metric.crosses xs) with
    | none => xs
    | some e => flood n (es.erase e) ((Metric.orient xs e).v :: xs)

def shore (F : Tree) (f : Edge) : Mask :=
  mark (flood (F.edges.length - 1) (F.edges.erase f) [f.u])

theorem flood_spec {xs : List Nat} {es : List Edge} {n : Nat} (room : es.length ≤ n) :
    xs ⊆ flood n es xs ∧ (flood n es xs).length ≤ xs.length + n ∧
    ∀ e ∈ es, mark (flood n es xs) e.u = mark (flood n es xs) e.v := by
  induction n generalizing xs es with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero room)]
    simp [flood]
  | succ n ih =>
    rw [flood]
    cases eq : es.find? (Metric.crosses xs) with
    | none =>
      refine ⟨List.Subset.refl _,Nat.le_add_right _ _,?_⟩
      intro e he
      simpa [Metric.crosses,mark] using List.find?_eq_none.mp eq e he
    | some a =>
      have mem := List.mem_of_find?_eq_some eq
      have hit := List.find?_some eq
      let ys := (Metric.orient xs a).v :: xs
      obtain ⟨sub,len,closed⟩ := ih (xs := ys) (es := es.erase a)
        (by rw [List.length_erase_of_mem mem];omega)
      have more : xs ⊆ ys := by simp [ys]
      refine ⟨List.Subset.trans more sub,?_,?_⟩
      · change (flood n (es.erase a) ys).length ≤ _
        rw [show xs.length + (n+1) = ys.length + n by simp [ys]; omega]
        exact len
      intro e he
      by_cases same : e = a
      · subst e
        have ends : a.u ∈ ys ∧ a.v ∈ ys := by
          by_cases hu : a.u ∈ xs
          · simp [ys,Metric.orient,hu]
          · have hv : a.v ∈ xs := by simpa [Metric.crosses,hu] using hit
            simp [ys,Metric.orient,hu,hv,Edge.flip]
        exact (mark_mem.mpr (sub ends.1)).trans (mark_mem.mpr (sub ends.2)).symm
      · exact closed _ ((List.mem_erase_of_ne same).mpr he)

structure Cut (F : Tree) (f : Edge) (P : Mask) : Prop where
  diff : P f.u ≠ P f.v
  rest : ∀ a ∈ F.edges.erase f, P a.u = P a.v

variable {G : Graph} {F : Tree} {e f : Edge} {P S : Mask}

theorem shore_cut (tree : Unordered G F) (hf : f ∈ F.edges) : Cut F f (shore F f) := by
  obtain ⟨keep,len,rest⟩ := flood_spec (xs := [f.u]) (es := F.edges.erase f)
    (n := F.edges.length - 1) (by rw [List.length_erase_of_mem hf];exact Nat.le_refl _)
  refine ⟨?_,rest⟩
  intro eq
  have all : ∀ a ∈ F.edges, shore F f a.u = shore F f a.v := by
    intro a ha
    by_cases same : a = f
    · exact same ▸ eq
    · exact rest _ ((List.mem_erase_of_ne same).mpr ha)
  have sub : F.vertices ⊆ flood (F.edges.length - 1) (F.edges.erase f) [f.u] := by
    intro v hv
    exact mark_mem.mp ((tree.joined _ all v hv _ (tree.ends f hf).1).trans
      (mark_mem.mpr (keep List.mem_cons_self)))
  have := length_subset tree.distinct sub
  have := tree.count
  simp only [List.length_cons,List.length_nil] at len
  have := List.length_pos_of_mem hf
  omega

theorem tree_of_joined (tree : Unordered G F) (j : Joined F S)
    {v : Nat} (hv : v ∈ F.vertices) (yes : S v = true) : Unordered G (restrict F S) := by
  have pos : 0 < F.vertices.countP S := List.countP_pos_iff.mpr ⟨v,hv,yes⟩
  have := tree.sparse _ pos
  unfold Joined at j
  exact tree.induced (by omega)

theorem crossing_inside (tree : Unordered G F) (j : Joined F S)
    (hu : e.u ∈ F.vertices) (hv : e.v ∈ F.vertices) (inside : internal S e = true)
    (cross : P e.u ≠ P e.v) :
    ∃ a ∈ F.edges, internal S a = true ∧ P a.u ≠ P a.v := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp inside
  have small := tree_of_joined tree j hu u
  apply Classical.byContradiction
  intro no
  apply cross
  apply small.joined P _ _ (List.mem_filter.mpr ⟨hu,u⟩) _ (List.mem_filter.mpr ⟨hv,v⟩)
  intro a ha
  obtain ⟨mem,hit⟩ := List.mem_filter.mp ha
  exact Classical.byContradiction (fun bad => no ⟨_,mem,hit,bad⟩)

theorem Cut.must (cut : Cut F f P) (tree : Unordered G F) (j : Joined F S)
    (hu : e.u ∈ F.vertices) (hv : e.v ∈ F.vertices) (inside : internal S e = true)
    (cross : P e.u ≠ P e.v) : internal S f = true := by
  obtain ⟨a,ha,hit,neq⟩ := crossing_inside tree j hu hv inside cross
  have same : a = f := Classical.byContradiction
    (fun bad => neq (cut.rest a ((List.mem_erase_of_ne bad).mpr ha)))
  exact same ▸ hit

end KMST.Closure
