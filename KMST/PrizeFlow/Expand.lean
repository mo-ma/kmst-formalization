import KMST.PrizeFlow.Credit

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth

def retainedDeals (p : Population) (vs : List Nat) :=
  p.deals.filter (fun o => decide (o.endpoints.seed ∈ vs))

def bundle (i : Input) (p : Population) :=
  let t := trim i p
  t.edges.filter (fun e => decide (e ∈ i.G.oriented)) ++
    (retainedDeals p t.vertices).flatMap (fun o => o.path.edges)

def output (i : Input) (p : Population) :=
  let es := bundle i p
  Metric.extendTree es.length es ⟨[i.root],[]⟩

variable {G : Graph} {vs : List Nat} {es : List Edge} {i : Input}
  {a : Budget} {p : Population} {o : Offer}

theorem finish_tree (n : Nat) (cur : Tree) (tree : Builds G cur.vertices cur.edges)
    (sub : es ⊆ G.oriented) (span : Metric.Spans cur.vertices es vs)
    (fuel : es.length ≤ n) :
    let t := Metric.extendTree n es cur
    Builds G t.vertices t.edges ∧ vs ⊆ t.vertices ∧ t.cost ≤ cur.cost + total Edge.weight es := by
  have stop {cur : Tree} {es : List Edge} (tree : Builds G cur.vertices cur.edges)
      (span : Metric.Spans cur.vertices es vs) (no : es.find? (Metric.crosses cur.vertices) = none) :
      Builds G cur.vertices cur.edges ∧ vs ⊆ cur.vertices ∧
        cur.cost ≤ cur.cost + total Edge.weight es := by
    have closed : ∀ e ∈ es, decide (e.u ∈ cur.vertices) = decide (e.v ∈ cur.vertices) := by
      intro e he
      simpa [Metric.crosses] using List.find?_eq_none.mp no e he
    have nn : 0 ≤ total Edge.weight es := Tree.nonneg ⟨[],es⟩
    exact ⟨tree,fun x hx => of_decide_eq_true (span (fun v => decide (v ∈ cur.vertices))
      (fun _ hv => decide_eq_true hv) closed x hx),by grind⟩
  induction n generalizing es cur with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fuel)
    exact stop tree span (by rw [nil];rfl)
  | succ n ih =>
    rw [Metric.extendTree]
    cases eq : es.find? (Metric.crosses cur.vertices) with
    | none => exact stop tree span eq
    | some e =>
      have he := List.mem_of_find?_eq_some eq
      have cut := List.find?_some eq
      obtain ⟨hin,old,fresh⟩ := Metric.orient_spec (sub he) cut
      let u := Metric.orient cur.vertices e
      let next : Tree := ⟨u.v :: cur.vertices,u :: cur.edges⟩
      have room : (es.erase e).length ≤ n := by rw [List.length_erase_of_mem he];omega
      obtain ⟨b,all,price⟩ := ih next (.attach tree hin old fresh)
        (List.Subset.trans List.erase_subset sub) (span.erase cut) room
      refine ⟨b,all,Rat.le_trans price ?_⟩
      rw [total_perm _ (List.perm_cons_erase he),total]
      have w : u.weight = e.weight := by unfold u Metric.orient;split <;> rfl
      change u.weight + cur.cost + _ ≤ _
      rw [w];grind

theorem Record.bundle_edges (h : Record i a p) :
    bundle i p ⊆ i.G.oriented := by
  intro e he
  rcases List.mem_append.mp he with old|bought
  · exact of_decide_eq_true (List.mem_filter.mp old).2
  obtain ⟨o,ho,mem⟩ := List.mem_flatMap.mp bought
  exact (h.good _ (List.mem_filter.mp ho).1).2.1.in_graph mem

theorem Record.bundle_span (h : Record i a p) (done : Complete i a.cash) :
    Metric.Spans [i.root] (bundle i p) (trim i p).vertices := by
  intro S start closed v hv
  have ok := h.pruning done
  refine (ok.tree.joined S ?_ _ hv _ (ok.keep List.mem_cons_self)).trans
    (start _ List.mem_cons_self)
  intro e he
  have mem := (scan_spec h.valid).sub (ok.edges.subset he)
  rcases List.mem_append.mp mem with orig|art
  · have inside : e ∈ i.G.oriented := List.mem_append_left _ (h.tight _ orig).1
    exact closed _ (List.mem_append_left _ (List.mem_filter.mpr ⟨he,decide_eq_true inside⟩))
  obtain ⟨o,ho,he'⟩ := List.mem_flatMap.mp art
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he'
  have kept : o ∈ retainedDeals p (trim i p).vertices := List.mem_filter.mpr
    ⟨ho,decide_eq_true (ok.tree.ends _ he).1⟩
  obtain ⟨_,tree,all,_⟩ := h.good _ ho
  exact tree.same_side (fun f hf => closed _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨o,kept,hf⟩))) _ (all List.mem_cons_self) _
      (all (List.mem_cons_of_mem _ hu))

theorem Record.expanded (h : Record i a p) (done : Complete i a.cash) :
    let t := output i p
    Builds i.G t.vertices t.edges ∧ (trim i p).vertices ⊆ t.vertices ∧
      t.cost ≤ total Edge.weight (bundle i p) := by
  obtain ⟨tree,sub,price⟩ := finish_tree (bundle i p).length ⟨[i.root],[]⟩
    (Builds.start i.validRoot) h.bundle_edges (h.bundle_span done) (Nat.le_refl _)
  exact ⟨tree,sub,by simpa only [Tree.cost,total,Rat.zero_add] using price⟩

def bill (p : Population) (vs : List Nat) :=
  total (fun o => o.path.cost) (retainedDeals p vs)

theorem bundle_price (i : Input) (p : Population) :
    total Edge.weight (bundle i p) ≤ (trim i p).cost + bill p (trim i p).vertices := by
  have paths (os : List Offer) :
      total Edge.weight (os.flatMap (fun o => o.path.edges)) = total (fun o => o.path.cost) os := by
    induction os with
    | nil => rfl
    | cons o os ih => rw [List.flatMap_cons,total_append,ih,total];rfl
  have keep (es : List Edge) :
      total Edge.weight (es.filter (fun e => decide (e ∈ i.G.oriented))) ≤ total Edge.weight es := by
    rw [filter_total]
    exact sum_le (by intro e _;split;exact Rat.le_refl;exact e.nonneg)
  simp only [bundle,total_append,paths,Tree.cost,bill]
  have := keep (trim i p).edges;grind

theorem Record.purchased (h : Record i a p) (vs : List Nat) :
    bill p vs ≤ explicit.alpha * dues p vs := by
  rw [bill,retainedDeals,filter_total,dues,← total_mul]
  apply sum_le
  intro o ho
  simp only [decide_eq_true_eq]
  split
  · exact (h.good o ho).2.2.2.2
  · rw [Rat.mul_zero];exact Rat.le_refl

theorem Record.pruned (h : Record i a p) (done : Complete i a.cash)
    {shadow : Cash} (ch : Chain i a.cash shadow p.bands)
    (ok : Budget.Sound i (prize i) explicit.beta a)
    (settled : Settled i a p) (cost : Charges i a p.bands) :
    let t := output i p
    Builds i.G t.vertices t.edges ∧ i.root ∈ t.vertices ∧
      Nonempty (Pruned explicit a.locked t.cost
        (prices.coeff * mass (run i).trace (assigned i t.vertices))) := by
  intro t
  let vs := (trim i p).vertices
  have small := h.pruning done
  obtain ⟨tree,sub,price⟩ := h.expanded done
  refine ⟨tree,sub (small.keep List.mem_cons_self),?_⟩
  rw [← prize_eq i tree.distinct]
  exact ⟨⟨dues p vs,total (prize i) vs,integrate i p.bands (meets i vs),
    (trim i p).cost,bill p vs,h.kept done ch ok settled,h.ordinary_bound done ch cost,
    h.purchased vs,Rat.le_trans price (bundle_price i p),
    subset_total small.tree.distinct tree.distinct sub (fun _ _ _ => prize_nn i _)⟩⟩

end KMST.PrizeFlow
