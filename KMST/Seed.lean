import KMST.Cut
import KMST.Selection

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A deterministic seed for §7.1. From every root greedily attach the
cheapest outgoing edge until k vertices are present. This handles zero
optima without a separate connected-component routine. The counters here
count inspected oriented edges, independently of the RAM implementation. -/
namespace KMST.Seed

def improve (e : Edge) : Option Edge → Option Edge
  | none => some e
  | some f => if e.weight ≤ f.weight then some e else some f

def scan (seen : List Nat) : List Edge → Option Edge × Nat
  | [] => (none, 0)
  | e :: es =>
    let prev := scan seen es
    (if e.u ∈ seen ∧ e.v ∉ seen then improve e prev.1 else prev.1, prev.2+1)

def Exits (seen : List Nat) (e : Edge) := e.u ∈ seen ∧ e.v ∉ seen

theorem visits (seen : List Nat) (es : List Edge) : (scan seen es).2 = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [scan, List.length_cons, ih]

theorem scan_spec (seen : List Nat) (es : List Edge) :
    match (scan seen es).1 with
    | none => ∀ f ∈ es, ¬ Exits seen f
    | some e => e ∈ es ∧ Exits seen e ∧ ∀ f ∈ es, Exits seen f → e.weight ≤ f.weight := by
  induction es with
  | nil => simp [scan]
  | cons e es ih =>
    simp only [scan]
    cases h : (scan seen es).1 with
    | none =>
      rw [h] at ih
      by_cases he : e.u ∈ seen ∧ e.v ∉ seen <;>
        simp [he, improve, Exits] at ih ⊢ <;> grind
    | some x =>
      rw [h] at ih
      by_cases he : e.u ∈ seen ∧ e.v ∉ seen
      · rw [if_pos he, improve]
        by_cases hx : e.weight ≤ x.weight <;> simp [hx, Exits] at ih ⊢ <;> grind
      · rw [if_neg he]
        simp [Exits] at *
        grind

def grow (G : Graph) : Nat → Tree → Tree × Nat
  | 0, cur => (cur, 0)
  | n+1, cur =>
    let step := scan cur.vertices G.oriented
    match step.1 with
    | none => (cur, step.2)
    | some e =>
      let rest := grow G n ⟨e.v :: cur.vertices, e :: cur.edges⟩
      (rest.1, step.2 + rest.2)

variable {G : Graph} {k : Nat} {t : Tree}

theorem grow_spec (comp : Builds G t.vertices t.edges) {r : Nat} (root : r ∈ t.vertices)
    (n : Nat) (cur : Tree) (b : Builds G cur.vertices cur.edges)
    (containsRoot : r ∈ cur.vertices) (room : cur.vertices.length + n ≤ t.vertices.length) :
    let result := grow G n cur
    Feasible G (cur.vertices.length + n) result.1 ∧
    result.1.cost ≤ cur.cost + (n : Rat)*t.cost ∧
    result.2 = n * G.oriented.length := by
  induction n generalizing cur with
  | zero =>
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · simp only [grow]; grind
    · simp [grow]
  | succ n ih =>
    obtain ⟨f, hf, hu, hv, price⟩ := comp.exit root containsRoot (by omega)
    have hscan := scan_spec cur.vertices G.oriented
    rw [grow]
    cases hs : (scan cur.vertices G.oriented).1 <;> rw [hs] at hscan
    · exact False.elim (hscan f hf ⟨hu, hv⟩)
    · rename_i e
      obtain ⟨he, ⟨old, fresh⟩, best⟩ := hscan
      have hec : e.weight ≤ t.cost := Rat.le_trans (best _ hf ⟨hu,hv⟩) price
      let next : Tree := ⟨e.v :: cur.vertices, e :: cur.edges⟩
      have count : next.vertices.length + n = cur.vertices.length + (n+1) := by
        simp only [next, List.length_cons]
        omega
      have ne : next.cost = e.weight + cur.cost := rfl
      obtain ⟨good, cheap, work⟩ := ih next (.attach b he old fresh)
        (List.mem_cons_of_mem _ containsRoot) (by rw [count]; exact room)
      rw [count] at good
      refine ⟨good, ?_, ?_⟩
      · change (grow G n next).1.cost ≤ _
        rw [Rat.natCast_add]
        grind
      · change (scan cur.vertices G.oriented).2 + (grow G n next).2 = _
        rw [visits, work, Nat.succ_mul, Nat.add_comm]

def fromRoot (G : Graph) (k r : Nat) := grow G (k-1) ⟨[r],[]⟩

theorem root_spec {r : Nat} (pos : 0 < k)
    (comp : Builds G t.vertices t.edges) (root : r ∈ t.vertices)
    (room : k ≤ t.vertices.length) :
    Feasible G k (fromRoot G k r).1 ∧ (fromRoot G k r).1.cost ≤ ((k-1 : Nat) : Rat)*t.cost ∧
      (fromRoot G k r).2 = (k-1)*G.oriented.length := by
  have hlen : [r].length + (k-1) = k := by simp; omega
  have h := grow_spec (t := t) comp root (k-1) ⟨[r],[]⟩
    (.start (comp.valid _ root)) (by simp) (by change [r].length + (k-1) ≤ _; omega)
  change Feasible G ([r].length + (k-1)) (fromRoot G k r).1 ∧
    (fromRoot G k r).1.cost ≤ 0 + ((k-1 : Nat) : Rat)*t.cost ∧ _ at h
  rw [hlen, Rat.zero_add] at h
  exact h

/-- The first root is zero. The other n-1 roots are enumerated exactly once. -/
def otherRoots (n : Nat) := (List.range (n-1)).map Nat.succ
def initial (G : Graph) (k : Nat) :=
  (choose (fromRoot G k 0).1 ((otherRoots G.n).map fun r => (fromRoot G k r).1)).1

theorem root_mem {r n : Nat} (hr : r < n) : r ∈ 0 :: otherRoots n := by
  cases r with
  | zero => simp
  | succ r =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), rfl⟩)

theorem feasible (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    Feasible G k (initial G k) := by
  obtain ⟨s, hs⟩ := conn
  have anyRoot (r : Nat) (hr : r < G.n) : Feasible G k (fromRoot G k r).1 :=
    (root_spec (t := s) pos hs.tree (hs.spans hr) (by rw [hs.quota]; exact cap)).1
  have hm := (choose_spec (fromRoot G k 0).1
    ((otherRoots G.n).map fun r => (fromRoot G k r).1)).1
  change initial G k ∈ _ at hm
  rcases List.mem_cons.mp hm with h | h
  · rw [h]; exact anyRoot 0 (by omega)
  · obtain ⟨r, hr, eq⟩ := List.mem_map.mp h
    rw [← eq]
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    have := List.mem_range.mp hu
    exact anyRoot _ (by omega)

theorem bound (pos : 0 < k) (ht : Feasible G k t) :
    (initial G k).cost ≤ ((k-1 : Nat) : Rat) * t.cost := by
  have ne : t.vertices ≠ [] := by
    intro he
    have h := ht.quota
    simp [he] at h
    omega
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ ne
  have h := root_spec (t := t) pos ht.tree hr (Nat.le_of_eq ht.quota.symm)
  have best := (choose_spec (fromRoot G k 0).1
    ((otherRoots G.n).map fun v => (fromRoot G k v).1)).2.1
  refine Rat.le_trans (best (fromRoot G k r).1 ?_) h.2.1
  rcases List.mem_cons.mp (root_mem (ht.tree.valid r hr)) with rfl | mem
  · simp
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, mem, rfl⟩)

theorem zero (pos : 0 < k) (ht : Feasible G k t) (free : t.cost = 0) :
    (initial G k).cost = 0 := by
  have h := bound pos ht
  rw [free, Rat.mul_zero] at h
  exact Rat.le_antisymm h (initial G k).nonneg

end KMST.Seed
