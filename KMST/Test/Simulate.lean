import KMST.Test.Focus

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

def Stable (H : Graph) (es : List Edge) := ∀ e ∈ es, ¬ fallen H e = true
def alternative (H : Graph) (es : List Edge) :=
  es.flatMap (fun e => Metric.path H e.u e.v)

variable {G H : Graph} {es fs : List Edge} {x y : Nat}
  {us : List Nat} {t : Tree} {e : Edge}

theorem Stable.pull (h : Stable H es) (sub : fs ⊆ es) : Stable H fs :=
  fun _ he => h _ (sub he)

theorem Stable.price (h : Stable H es) :
    total Edge.weight (alternative H es) ≤ total Edge.weight es := by
  rw [alternative,sum_routes]
  apply PrizeFlow.sum_le
  intro a ha
  change Metric.distance H a.u a.v ≤ a.weight
  have no := h a ha
  simp only [fallen,decide_eq_true_eq] at no
  grind

theorem simulate (conn : Connected H) (size : H.n = G.n) (input : es ⊆ G.oriented) :
    alternative H es ⊆ H.oriented ∧
    ∀ S, PrizeFlow.Flat (alternative H es) S → PrizeFlow.Flat es S := by
  have route (e : Edge) (he : e ∈ es) : Walk H e.u e.v (Metric.path H e.u e.v) := by
    obtain ⟨l,r⟩ := Graph.oriented_bounds (input he)
    rw [← size] at l r
    exact (Metric.shortest conn l r).1
  constructor
  · intro a ha
    obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp ha
    exact (route _ he).input mem
  · intro S flat e he
    exact (route _ he).agree S (fun _ h => flat _ (List.mem_flatMap.mpr ⟨_,he,h⟩))

theorem Stable.tree (h : Stable H t.edges) (conn : Connected H) (size : H.n = G.n)
    (join : Joins G us t) (hx : x ∈ us) : (steiner H x us).cost ≤ t.cost := by
  obtain ⟨sub,eq⟩ := simulate conn size join.1.in_graph
  have valid : us ⊆ List.range H.n := by
    rw [size];exact fun _ hu => List.mem_range.mpr (join.1.valid _ (join.2 hu))
  refine Rat.le_trans (steiner_compare conn hx valid sub ?_) h.price
  intro S start closed u hu
  exact (join.1.same_side (eq _ closed) _ (join.2 hu) _ (join.2 hx)).trans
    (start _ List.mem_cons_self)

theorem Stable.travel (h : Stable H (Metric.path G x y)) (conn : Connected H)
    (old : Connected G) (size : H.n = G.n) (hx : x < G.n) (hy : y < G.n) :
    Metric.distance H x y ≤ Metric.distance G x y := by
  have w := (Metric.shortest old hx hy).1
  obtain ⟨sub,eq⟩ := simulate conn size w.input
  refine Rat.le_trans (route_price conn (by rw [size];exact hx) sub ?_) h.price
  intro S ne
  apply Classical.byContradiction
  intro no
  have flat : PrizeFlow.Flat (alternative H (Metric.path G x y)) S :=
    fun a ha => Classical.byContradiction (fun bad => no ⟨a,ha,bad⟩)
  exact ne (w.agree _ (eq _ flat))

end KMST.Test
