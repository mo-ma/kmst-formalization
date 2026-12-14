import KMST.Growth.Inactive
import KMST.Growth.Subtree

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Deterministic pruning with protected vertices. Scan the fixed list
of inactive components again after each removal. A successful scan
strictly decreases the vertex count. -/
namespace KMST.Growth
section
variable [funding : Funding]

def removable (Z : List Nat) (t : Tree) (c : Site) :=
  !(Z.any c.side) && decide (boundary c t.edges = 1)

def peel (cs : List Site) (Z : List Nat) : Nat → Tree → Tree × Nat
  | 0, t => (t,0)
  | n+1, t =>
    match cs.find? (removable Z t) with
    | none => (t,1)
    | some c =>
      let next := peel cs Z n (restrict t (outside c.side))
      (next.1,next.2+1)

def prune (i : Input) := peel (inactive i) i.fixed i.G.n (raw i)
def pruned (i : Input) := (prune i).1

structure Pruning (G : Graph) (cs : List Site) (Z : List Nat) (start t : Tree) : Prop where
  tree : Unordered G t
  vertices : t.vertices.Sublist start.vertices
  edges : t.edges.Sublist start.edges
  keep : Z ⊆ t.vertices
  done : ∀ c ∈ cs, ¬removable Z t c = true
  omitted : ∀ v ∈ start.vertices, v ∉ t.vertices →
    ∃ c ∈ cs, c.side v = true ∧ ∀ u ∈ t.vertices, c.side u = false

variable {G : Graph} {i : Input} {Z : List Nat} {cs : List Site} {t : Tree} {c : Site}

theorem removable_iff : removable Z t c = true ↔
    (∀ u ∈ Z, c.side u = false) ∧ boundary c t.edges = 1 := by
  simp [removable,List.any_eq_false]

theorem peel_spec (n : Nat) (h : Unordered G t) (keep : Z ⊆ t.vertices)
    (room : t.vertices.length ≤ n) (nonempty : Z ≠ []) :
    Pruning G cs Z t (peel cs Z n t).1 ∧ (peel cs Z n t).2 ≤ n := by
  induction n generalizing t with
  | zero => have := h.count; omega
  | succ n ih =>
    rw [peel]
    cases eq : cs.find? (removable Z t) with
    | none =>
      exact ⟨⟨h,.refl _,.refl _,keep,List.find?_eq_none.mp eq,
        fun _ hv no => False.elim (no hv)⟩,Nat.succ_le_succ (Nat.zero_le _)⟩
    | some c =>
      obtain ⟨safe,one⟩ := removable_iff.mp (List.find?_some eq)
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil Z nonempty
      obtain ⟨tree,lt⟩ := h.remove (S := c.side) one (keep hr) (safe _ hr)
      have held : Z ⊆ (restrict t (outside c.side)).vertices := by
        intro u hu
        exact List.mem_filter.mpr ⟨keep hu,by simp [outside,safe _ hu]⟩
      obtain ⟨ok,steps⟩ := ih tree held (by omega)
      refine ⟨⟨ok.tree,ok.vertices.trans List.filter_sublist,ok.edges.trans List.filter_sublist,
        ok.keep,ok.done,?_⟩,Nat.succ_le_succ steps⟩
      intro v hv no
      cases yes : c.side v with
      | false => exact ok.omitted v (List.mem_filter.mpr ⟨hv,by simp [outside,yes]⟩) no
      | true =>
        refine ⟨c,List.mem_of_find?_eq_some eq,yes,?_⟩
        intro u hu
        have hu' := (List.mem_filter.mp (ok.vertices.subset hu)).2
        simpa [outside] using hu'

theorem prune_spec (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) :
    Pruning i.G (inactive i) i.fixed (raw i) (pruned i) ∧ (prune i).2 ≤ i.G.n :=
  peel_spec _ (raw_tree conn) valid (by simp [raw,Input.vertices]) (by simp [Input.fixed])

theorem pruned_order (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) :
    Feasible i.G (pruned i).vertices.length (orderTree (pruned i) i.root) ∧
    (orderTree (pruned i) i.root).cost = (pruned i).cost ∧
    Metric.Preserves (pruned i).edges (orderTree (pruned i) i.root).edges := by
  have ok := (prune_spec conn valid).1
  exact ok.tree.order (ok.keep List.mem_cons_self)

theorem pruned_twice (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (hc : c ∈ inactive i) {v : Nat} (hv : v ∈ (pruned i).vertices) (hit : c.side v = true) :
    2 ≤ boundary c (pruned i).edges := by
  have ok := (prune_spec conn valid).1
  have safe : ∀ w ∈ i.fixed, c.side w = false := by
    intro w hw
    cases hs : c.side w with
    | false => rfl
    | true => exact False.elim ((run_paid hc w (valid hw) hs).1 hw)
  have notOne : boundary c (pruned i).edges ≠ 1 := fun h =>
    ok.done _ hc (removable_iff.mpr ⟨safe,h⟩)
  have pos : 0 < boundary c (pruned i).edges := by
    apply boundary_pos.mpr
    apply Classical.byContradiction
    intro no
    have eq := ok.tree.joined c.side (fun e he =>
      Classical.byContradiction (fun ne => no ⟨e,he,ne⟩)) v hv i.root (ok.keep List.mem_cons_self)
    rw [hit,safe _ List.mem_cons_self] at eq
    contradiction
  omega

end

variable {i : Input} {s : State} {v : Nat}

theorem high_prune {tol : Rat} (short : Short i tol) (high : tol < i.price) :
    pruned i = raw i ∧ (pruned i).vertices.length = i.G.n := by
  have eq : pruned i = raw i := by
    unfold pruned prune
    rw [high_inactive short high]
    cases i.G.n <;> rfl
  exact ⟨eq,by rw [eq]; exact List.length_range⟩

end KMST.Growth
