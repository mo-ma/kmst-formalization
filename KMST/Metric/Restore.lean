import KMST.Cut

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Reconstruct a tree from an undirected edge pool. The pool can include
repeated edges. One occurrence is removed at each successful attachment.
Any statistic invariant under edge reversal is preserved up to permutation
when the unused occurrences are included. -/
namespace KMST.Metric

def Spans (seen : List Nat) (pool : List Edge) (targets : List Nat) :=
  ∀ S : Nat → Bool, (∀ x ∈ seen, S x = true) →
    (∀ e ∈ pool, S e.u = S e.v) → ∀ v ∈ targets, S v = true

def crosses (seen : List Nat) (e : Edge) :=
  decide (e.u ∈ seen) != decide (e.v ∈ seen)

def orient (seen : List Nat) (e : Edge) := if e.u ∈ seen then e else e.flip

def extendTree : Nat → List Edge → Tree → Tree
  | 0, _, t => t
  | n+1, pool, t =>
    match pool.find? (crosses t.vertices) with
    | none => t
    | some e =>
      let a := orient t.vertices e
      extendTree n (pool.erase e) ⟨a.v :: t.vertices,a :: t.edges⟩

def extract (k r : Nat) (pool : List Edge) :=
  extendTree (k-1) pool ⟨[r], []⟩

variable {G : Graph} {seen targets : List Nat} {pool : List Edge} {e : Edge}

theorem Spans.exit (h : Spans seen pool targets) (nd : targets.Nodup)
    (lt : seen.length < targets.length) : pool.find? (crosses seen) ≠ none := by
  intro no
  have sub : targets ⊆ seen := by
    have closed : ∀ e ∈ pool, decide (e.u ∈ seen) = decide (e.v ∈ seen) := by
      intro e he
      simpa [crosses] using List.find?_eq_none.mp no e he
    intro x hx
    exact of_decide_eq_true (h (fun v => decide (v ∈ seen))
      (fun _ hv => decide_eq_true hv) closed x hx)
  exact Nat.not_le.mpr lt (length_subset nd sub)

theorem orient_spec (he : e ∈ G.oriented) (cut : crosses seen e = true) :
    orient seen e ∈ G.oriented ∧ (orient seen e).u ∈ seen ∧ (orient seen e).v ∉ seen := by
  by_cases hu : e.u ∈ seen
  · exact ⟨by rw [orient,if_pos hu]; exact he,by rw [orient,if_pos hu]; exact hu,
      by rw [orient,if_pos hu]; simpa [crosses,hu] using cut⟩
  · rw [orient,if_neg hu]
    exact ⟨Graph.flip_mem he,by simpa [crosses,hu,Edge.flip] using cut,hu⟩

theorem Spans.erase (h : Spans seen pool targets) (cut : crosses seen e = true) :
    Spans ((orient seen e).v :: seen) (pool.erase e) targets := by
  intro S all closed
  apply h S (fun _ hx => all _ (List.mem_cons_of_mem _ hx))
  intro a ha
  by_cases eq : a = e
  · subst a
    have head := all _ List.mem_cons_self
    by_cases hu : e.u ∈ seen
    · rw [orient,if_pos hu] at head
      exact (all _ (List.mem_cons_of_mem _ hu)).trans head.symm
    · have hv : e.v ∈ seen := by simpa [crosses,hu] using cut
      rw [orient,if_neg hu] at head
      exact head.trans (all _ (List.mem_cons_of_mem _ hv)).symm
  · exact closed _ ((List.mem_erase_of_ne eq).mpr ha)

def Preserves (before after : List Edge) :=
  ∀ (α : Type) (f : Edge → α), (∀ e, f e.flip = f e) →
    (before.map f).Perm (after.map f)

theorem extend_spec (n : Nat) (cur : Tree) (b : Builds G cur.vertices cur.edges)
    (inside : pool ⊆ G.oriented) (cover : Spans cur.vertices pool targets)
    (nd : targets.Nodup) (room : cur.vertices.length + n ≤ targets.length) :
    let t := extendTree n pool cur
    Feasible G (cur.vertices.length + n) t ∧
      ∃ rest, Preserves (cur.edges ++ pool) (t.edges ++ rest) := by
  induction n generalizing cur pool with
  | zero => exact ⟨⟨b,rfl⟩,pool,fun _ _ _ => .refl _⟩
  | succ n ih =>
    rw [extendTree]
    cases eq : pool.find? (crosses cur.vertices) with
    | none => exact False.elim (cover.exit nd (by omega) eq)
    | some e =>
      have he := List.mem_of_find?_eq_some eq
      have cut := List.find?_some eq
      obtain ⟨hin,old,fresh⟩ := orient_spec (inside he) cut
      let a := orient cur.vertices e
      let next : Tree := ⟨a.v :: cur.vertices,a :: cur.edges⟩
      have len : next.vertices.length + n = cur.vertices.length + (n+1) := by
        simp only [next,List.length_cons]; omega
      obtain ⟨ft,rest,perm⟩ := ih next (.attach b hin old fresh)
        (List.Subset.trans List.erase_subset inside) (cover.erase cut) (by omega)
      rw [len] at ft
      refine ⟨ft,rest,?_⟩
      intro α f rev
      apply List.Perm.trans _ (perm α f rev)
      have pp := ((List.perm_cons_erase he).append_left cur.edges).trans List.perm_middle
      have fa : f a = f e := by unfold a orient; split <;> simp [rev]
      simpa only [next,List.cons_append,List.map_cons,fa] using pp.map f

theorem extract_spec {k r : Nat} (pos : 0 < k) (hr : r < G.n)
    (inside : pool ⊆ G.oriented) (cover : Spans [r] pool targets)
    (nd : targets.Nodup) (room : k ≤ targets.length) :
    Feasible G k (extract k r pool) ∧
    ∃ rest, Preserves pool ((extract k r pool).edges ++ rest) := by
  have eq : [r].length + (k-1) = k := by simp; omega
  have h := extend_spec (k-1) ⟨[r],[]⟩ (.start hr) inside cover nd (by rw [eq];exact room)
  simpa only [eq,List.nil_append,extract] using h

theorem preserves_cost {xs ys : List Edge} (p : Preserves xs ys) :
    total Edge.weight xs = total Edge.weight ys := by
  have wt (l : List Edge) : total id (l.map Edge.weight) = total Edge.weight l := by
    induction l with
    | nil => rfl
    | cons e es ih => simp only [List.map_cons,total,id_eq,ih]
  rw [← wt,← wt ys]
  exact total_perm _ (p _ Edge.weight (fun _ => rfl))

theorem extract_bound {k r : Nat} (pos : 0 < k) (hr : r < G.n)
    (inside : pool ⊆ G.oriented) (cover : Spans [r] pool targets)
    (nd : targets.Nodup) (room : k ≤ targets.length) :
    Feasible G k (extract k r pool) ∧ (extract k r pool).cost ≤ total Edge.weight pool := by
  obtain ⟨f,rest,p⟩ := extract_spec pos hr inside cover nd room
  have non : 0 ≤ total Edge.weight rest := Tree.nonneg ⟨[],rest⟩
  refine ⟨f,?_⟩
  rw [preserves_cost p,total_append,Tree.cost]
  grind

end KMST.Metric
