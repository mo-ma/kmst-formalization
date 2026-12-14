import KMST.Pieces

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Graph and output specification. Edges carry their actual rational cost.
A tree is built from a vertex by attaching one new vertex along an input
edge in either orientation. Lists record attachments newest first. -/
namespace KMST

structure Edge where
  u : Nat
  v : Nat
  weight : Rat
  nonneg : 0 ≤ weight
  deriving Repr, DecidableEq

def Edge.flip (e : Edge) : Edge := ⟨e.v, e.u, e.weight, e.nonneg⟩
def Edge.encode (e : Edge) : List Nat := [e.u, e.v, e.weight.num.natAbs, e.weight.den]

structure Graph where
  n : Nat
  edges : List Edge
  endpoints : ∀ e ∈ edges, e.u < n ∧ e.v < n

def Graph.encode (G : Graph) (k : Nat) :=
  G.n :: k :: G.edges.length :: G.edges.flatMap Edge.encode

def Graph.oriented (G : Graph) := G.edges ++ G.edges.map Edge.flip

structure Tree where
  vertices : List Nat
  edges : List Edge
  deriving Repr

def Tree.cost (t : Tree) := total Edge.weight t.edges
def Tree.encode (t : Tree) := t.vertices ++ t.edges.flatMap Edge.encode

inductive Builds (G : Graph) : List Nat → List Edge → Prop where
  | start {v : Nat} (valid : v < G.n) : Builds G [v] []
  | attach {vs : List Nat} {es : List Edge} {e : Edge}
      (prev : Builds G vs es) (input : e ∈ G.oriented)
      (old : e.u ∈ vs) (fresh : e.v ∉ vs) : Builds G (e.v :: vs) (e :: es)

structure Feasible (G : Graph) (k : Nat) (t : Tree) : Prop where
  tree : Builds G t.vertices t.edges
  quota : t.vertices.length = k

def Connected (G : Graph) := ∃ t, Feasible G G.n t
def Optimal (G : Graph) (k : Nat) (t : Tree) :=
  Feasible G k t ∧ ∀ s, Feasible G k s → t.cost ≤ s.cost

variable {G : Graph} {k : Nat} {vs : List Nat} {es : List Edge} {t : Tree}

theorem Builds.distinct (b : Builds G vs es) : vs.Nodup := by
  induction b with
  | start => simp
  | attach _ _ _ fresh ih => exact List.nodup_cons.mpr ⟨fresh, ih⟩

theorem Builds.valid (b : Builds G vs es) : ∀ v ∈ vs, v < G.n := by
  induction b with
  | start hv => simpa using hv
  | @attach vs es e _ he _ _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · rcases List.mem_append.mp he with he | he
      · exact (G.endpoints e he).2
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact (G.endpoints e' he').1
    · exact ih _ hv

theorem Builds.count (b : Builds G vs es) : vs.length = es.length + 1 := by
  induction b with
  | start => rfl
  | attach _ _ _ _ ih => simp [ih]

theorem Tree.nonneg (t : Tree) : 0 ≤ t.cost := by
  unfold cost
  induction t.edges with
  | nil => exact Rat.le_refl
  | cons e es ih =>
    rw [total]
    have := e.nonneg
    grind

/-- Truncate a leaf insertion order, preserving the original edge costs. -/
theorem Builds.trim (b : Builds G vs es) (pos : 0 < k) (enough : k ≤ vs.length) :
    ∃ s, Feasible G k s ∧ s.cost ≤ total Edge.weight es := by
  induction b with
  | @start v valid =>
    refine ⟨⟨[v], []⟩, ⟨.start valid, ?_⟩, Rat.le_refl⟩
    simp only [List.length_cons, List.length_nil] at *
    omega
  | @attach vs es e prev input old fresh ih =>
    by_cases h : k ≤ vs.length
    · obtain ⟨s, hs, hc⟩ := ih h
      refine ⟨s, hs, ?_⟩
      rw [total]
      have := e.nonneg
      grind
    · refine ⟨⟨e.v :: vs, e :: es⟩, ⟨.attach prev input old fresh, ?_⟩, Rat.le_refl⟩
      simp only [List.length_cons] at *
      omega

/-- A finite list of possible costs. Only used to establish existence of
an optimum. It is intentionally absent from the algorithm. -/
private def values (G : Graph) : Nat → List Rat
  | 0 => [0]
  | n+1 => G.oriented.flatMap fun e => (values G n).map (e.weight + ·)

private theorem covered (b : Builds G vs es) :
    total Edge.weight es ∈ values G es.length := by
  induction b with
  | start => simp [values, total]
  | @attach vs es e _ he _ _ ih =>
    rw [List.length_cons, values]
    exact List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨_, ih, rfl⟩⟩

private theorem minimum (P : Rat → Prop) (xs : List Rat)
    (someVal : ∃ x ∈ xs, P x) :
    ∃ x, P x ∧ ∀ y ∈ xs, P y → x ≤ y := by
  classical
  induction xs with
  | nil => simp at someVal
  | cons a xs ih =>
    by_cases tail : ∃ x ∈ xs, P x
    · obtain ⟨x, hx, best⟩ := ih tail
      by_cases left : P a ∧ a ≤ x
      · refine ⟨a, left.1, ?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Rat.le_refl
        · exact Rat.le_trans left.2 (best y hy py)
      · refine ⟨x, hx, ?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl | hy
        · grind
        · exact best _ hy py
    · obtain ⟨x, hx, px⟩ := someVal
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨x, px, ?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Rat.le_refl
        · exact False.elim (tail ⟨_, hy, py⟩)
      · exact False.elim (tail ⟨_, hx, px⟩)

theorem exists_optimal (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    ∃ t, Optimal G k t := by
  obtain ⟨span, hs⟩ := conn
  obtain ⟨s, fs, _⟩ := hs.tree.trim pos (hs.quota.symm ▸ cap)
  have mem (u : Tree) (fu : Feasible G k u) : u.cost ∈ values G (k-1) := by
    rw [← fu.quota, fu.tree.count, Nat.add_sub_cancel]
    exact covered fu.tree
  let P := fun c => ∃ u, Feasible G k u ∧ u.cost = c
  obtain ⟨_, ⟨u, hu, rfl⟩, best⟩ := minimum P (values G (k-1))
    ⟨s.cost, mem s fs, s, fs, rfl⟩
  exact ⟨u, hu, fun z hz => best _ (mem z hz) ⟨z, hz, rfl⟩⟩

end KMST
