import KMST.Purchase.Credit

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Pay for each purchased part once, regardless of the number or
direction of shortcuts that appear in the candidate tree. -/
namespace KMST.Purchase
open Growth Metric

def Supports (ps : List Parcel) (e : Edge) :=
  ∃ p ∈ ps, e.u ∈ p.nodes ∧ e.v = p.link.v

instance (ps : List Parcel) (e : Edge) : Decidable (Supports ps e) := by
  unfold Supports;infer_instance

def Controlled (G H : Graph) (ps : List Parcel) :=
  H.n = G.n ∧ ∀ e ∈ H.edges, e ∈ G.edges ∨ Supports ps e

def pool (G : Graph) (ps : List Parcel) (t : Tree) :=
  t.edges.filter (fun e => decide (e ∈ G.oriented)) ++ ps.flatMap Parcel.edges

def restore (i : Input) (ps : List Parcel) (t : Tree) (k : Nat) :=
  extract k i.root (pool i.G ps t)

variable {i : Input} {t : Tree} {H : Graph} {tol : Rat} {ps : List Parcel}
  {X : List Nat} {p : Parcel} {e : Edge} {k : Nat}

theorem Linked.inside (h : Linked i tol X p) : p.edges ⊆ i.G.oriented :=
  List.cons_subset.mpr ⟨List.mem_append_left _ h.input,h.sound.input⟩

theorem Linked.route (h : Linked i tol X p) (S : Nat → Bool)
    (closed : ∀ a ∈ p.edges, S a.u = S a.v) (yes : e.u ∈ p.nodes) (endpt : e.v = p.link.v) :
    S e.u = S e.v := by
  have start := h.sound.reach S (fun a ha => closed a (List.mem_cons_of_mem _ ha)) _ yes
  rw [start,← h.center,endpt]
  exact closed _ List.mem_cons_self

theorem pool_price (i : Input) (ps : List Parcel) (t : Tree) :
    total Edge.weight (pool i.G ps t) ≤ t.cost + total Piece.bill (quotes i ps) := by
  have keep (es : List Edge) :
      total Edge.weight (es.filter (fun e => decide (e ∈ i.G.oriented))) ≤ total Edge.weight es := by
    induction es with
    | nil => exact Rat.le_refl
    | cons e es ih =>
      rw [List.filter_cons,total]
      have := e.nonneg
      split
      · rw [total];grind
      · grind
  have purchased : total Edge.weight (ps.flatMap Parcel.edges) = total Piece.bill (quotes i ps) := by
    unfold quotes
    induction ps with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons,total_append,Parcel.edges,total,ih,List.map_cons,total]
      change b.link.weight + b.part.cost + _ = b.part.cost + b.link.weight + _
      grind
  rw [pool,total_append,purchased,Tree.cost]
  have := keep t.edges;grind

theorem can_replace (link : ∀ p ∈ ps, Linked i tol X p)
    (control : Controlled i.G H ps) (tree : Unordered H t) (S : Nat → Bool)
    (closed : ∀ e ∈ pool i.G ps t, S e.u = S e.v) :
    ∀ e ∈ t.edges, S e.u = S e.v := by
  have supported {a : Edge} (yes : Supports ps a) : S a.u = S a.v := by
    obtain ⟨p,hp,hit,eq⟩ := yes
    exact (link _ hp).route S (fun e he => closed _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,hp,he⟩))) hit eq
  intro e he
  have ordinary (yes : e ∈ i.G.oriented) : S e.u = S e.v :=
    closed _ (List.mem_append_left _ (List.mem_filter.mpr ⟨he,decide_eq_true yes⟩))
  rcases List.mem_append.mp (tree.input he) with orig|rev
  · rcases control.2 _ orig with old|bought
    · exact ordinary (List.mem_append_left _ old)
    · exact supported bought
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp rev
    rcases control.2 _ ha with old|bought
    · exact ordinary (Graph.flip_mem (List.mem_append_left _ old))
    · exact (supported bought).symm

theorem restore_spec (link : ∀ p ∈ ps, Linked i tol X p)
    (control : Controlled i.G H ps) (tree : Unordered H t)
    (root : i.root ∈ t.vertices) (pos : 0 < k) (cap : k ≤ t.vertices.length) :
    Feasible i.G k (restore i ps t k) ∧
      (restore i ps t k).cost ≤ t.cost + total Piece.bill (quotes i ps) := by
  have inside : pool i.G ps t ⊆ i.G.oriented := by
    intro e he
    rcases List.mem_append.mp he with kept|bought
    · exact of_decide_eq_true (List.mem_filter.mp kept).2
    · obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp bought
      exact (link _ hp).inside mem
  have span : Spans [i.root] (pool i.G ps t) t.vertices := by
    intro S start closed v hv
    exact (tree.joined S (can_replace link control tree S closed) v hv _ root).trans
      (start _ List.mem_cons_self)
  obtain ⟨ft,cost⟩ := extract_bound pos i.validRoot inside span tree.distinct cap
  exact ⟨ft,Rat.le_trans cost (pool_price i ps t)⟩

end KMST.Purchase
