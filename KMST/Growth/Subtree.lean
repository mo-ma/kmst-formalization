import KMST.Growth.Forest
import KMST.Metric.Walk
import KMST.Growth.Connector

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Unordered edge representations used during pruning. Sparsity and
an exact edge count imply cut connectivity. A single boundary edge
allows either side to be removed while preserving that equality. -/
namespace KMST.Growth
variable [funding : Funding]

def outside (S : Nat → Bool) := fun v => !(S v)
def degree (S : Nat → Bool) (es : List Edge) :=
  es.countP fun e => decide (S e.u ≠ S e.v)

theorem split_counts {α : Type} (S : α → Bool) (l : List α) :
    l.countP S + l.countP (fun v => !(S v)) = l.length := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,← List.length_append]
  exact (List.filter_append_perm _ _).length_eq

theorem split_edges (S : Nat → Bool) (es : List Edge) :
    es.countP (internal S) + es.countP (internal (outside S)) + degree S es = es.length := by
  unfold degree
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.countP_cons,List.length_cons]
    cases hu : S e.u <;> cases hv : S e.v <;> simp [outside,internal,hu,hv] at * <;> omega

def restrict (t : Tree) (S : Nat → Bool) : Tree :=
  ⟨t.vertices.filter S,t.edges.filter (internal S)⟩

structure Unordered (G : Graph) (t : Tree) : Prop where
  distinct : t.vertices.Nodup
  valid : ∀ v ∈ t.vertices, v < G.n
  input : t.edges ⊆ G.oriented
  ends : ∀ e ∈ t.edges, e.u ∈ t.vertices ∧ e.v ∈ t.vertices
  sparse : Sparse t.vertices t.edges
  count : t.edges.length + 1 = t.vertices.length

variable {G : Graph} {i : Input} {t : Tree} {S : Nat → Bool} {r : Nat}

def raw (i : Input) : Tree := ⟨i.vertices,(run i).recorded⟩

theorem raw_tree (conn : Connected i.G) : Unordered i.G (raw i) where
  distinct := List.nodup_range
  valid := fun _ h => List.mem_range.mp h
  input := records_inside i
  ends := by
    intro e he
    obtain ⟨hu,hv⟩ := Graph.oriented_bounds (records_inside i he)
    exact ⟨List.mem_range.mpr hu,List.mem_range.mpr hv⟩
  sparse := records_sparse conn
  count := by simpa only [raw,Input.vertices,List.length_range] using (spanning_spec conn).2.2

theorem Unordered.joined (h : Unordered G t) (f : Nat → Bool)
    (closed : ∀ e ∈ t.edges, f e.u = f e.v) (u : Nat) (hu : u ∈ t.vertices)
    (v : Nat) (hv : v ∈ t.vertices) : f u = f v := by
  have same (x y : Nat) (hx : x ∈ t.vertices) (hy : y ∈ t.vertices)
      (yes : f x = true) (no : f y = false) : False := by
    have pos : 0 < t.vertices.countP f := List.countP_pos_iff.mpr ⟨x,hx,yes⟩
    have neg : 0 < t.vertices.countP (outside f) := List.countP_pos_iff.mpr ⟨y,hy,by simp [outside,no]⟩
    have zero : degree f t.edges = 0 := List.countP_eq_zero.mpr
      (by intro e he; simp [closed e he])
    have := h.sparse f pos
    have := h.sparse (outside f) neg
    have := split_edges f t.edges
    have sum : t.vertices.countP f + t.vertices.countP (outside f) = t.vertices.length :=
      split_counts _ _
    have := h.count
    omega
  cases left : f u <;> cases right : f v
  · rfl
  · exact False.elim (same _ _ hv hu right left)
  · exact False.elim (same _ _ hu hv left right)
  · rfl

theorem Unordered.induced (h : Unordered G t)
    (count : t.edges.countP (internal S) + 1 = t.vertices.countP S) :
    Unordered G (restrict t S) where
  distinct := h.distinct.sublist List.filter_sublist
  valid := fun _ hv => h.valid _ (List.mem_filter.mp hv).1
  input := fun _ he => h.input (List.mem_filter.mp he).1
  ends := by
    intro e he
    obtain ⟨mem,yes⟩ := List.mem_filter.mp he
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨u,v⟩ := h.ends _ mem
    exact ⟨List.mem_filter.mpr ⟨u,hu⟩,List.mem_filter.mpr ⟨v,hv⟩⟩
  sparse := by
    intro P pos
    simp only [restrict,List.countP_filter] at pos ⊢
    have eq : (fun e => internal P e && internal S e) = internal (fun v => P v && S v) := by
      funext e
      simp only [internal,Bool.and_left_comm,Bool.and_comm]
    rw [eq]
    exact h.sparse _ pos
  count := by simpa only [restrict,List.countP_eq_length_filter] using count

theorem Unordered.remove (h : Unordered G t) (leaf : degree S t.edges = 1)
    (root : r ∈ t.vertices) (safe : S r = false) :
    Unordered G (restrict t (outside S)) ∧ (restrict t (outside S)).vertices.length <
      t.vertices.length := by
  have crossing : 0 < degree S t.edges := by omega
  obtain ⟨e,he,cut⟩ := List.countP_pos_iff.mp crossing
  have diff : S e.u ≠ S e.v := of_decide_eq_true cut
  obtain ⟨hu,hv⟩ := h.ends _ he
  have pos : 0 < t.vertices.countP S := by
    apply List.countP_pos_iff.mpr
    cases eq : S e.u with
    | true => exact ⟨_,hu,eq⟩
    | false => exact ⟨_,hv,by grind⟩
  have neg : 0 < t.vertices.countP (outside S) :=
    List.countP_pos_iff.mpr ⟨r,root,by simp [outside,safe]⟩
  have := h.sparse S pos
  have := h.sparse (outside S) neg
  have := split_edges S t.edges
  have sum : t.vertices.countP S + t.vertices.countP (outside S) = t.vertices.length :=
    split_counts _ _
  have := h.count
  refine ⟨h.induced (S := outside S) (by omega),?_⟩
  change (t.vertices.filter (outside S)).length < _
  rw [← List.countP_eq_length_filter]
  omega

def orderTree (t : Tree) (r : Nat) := Metric.extract t.vertices.length r t.edges

theorem Unordered.order (h : Unordered G t) (hr : r ∈ t.vertices) :
    Feasible G t.vertices.length (orderTree t r) ∧ (orderTree t r).cost = t.cost ∧
    Metric.Preserves t.edges (orderTree t r).edges := by
  have span : Metric.Spans [r] t.edges t.vertices := by
    intro S root closed v hv
    exact (h.joined S closed v hv r hr).trans (root _ List.mem_cons_self)
  obtain ⟨ft,rest,perm⟩ := Metric.extract_spec (List.length_pos_of_mem hr) (h.valid _ hr)
    h.input span h.distinct (Nat.le_refl _)
  have len := (perm Rat Edge.weight (fun _ => rfl)).length_eq
  simp only [List.length_map,List.length_append] at len
  have := h.count
  have := ft.tree.count
  have := ft.quota
  have nil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [nil,List.append_nil] at perm
  exact ⟨ft,(Metric.preserves_cost perm).symm,perm⟩

end KMST.Growth
