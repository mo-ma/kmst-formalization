import KMST.Test.Parallel

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth PrizeFlow

def selectEdge (q : Scale) (G H : Graph) (t : Tree) :=
  t.edges.getLast?.bind (fun e => (pool (recipe q G e)).find? (fallen H))

def lift (q : Scale) (G H : Graph) (r : Nat) (t : Tree) :=
  focus r (Test.unroll q G t.edges).edges (selectEdge q G H t)

variable {G H : Graph} {p q : Scale} {r : Nat} {vs : List Nat} {e : Edge} {t : Tree}

theorem Expanded.spans {b : Bundle} {es : List Edge}
    (h : Expanded q G vs es b) (hr : r ∈ vs) : Metric.Spans [r] b.edges (vs ++ b.ids) := by
  intro S root closed u hu
  exact (h.joined S closed _ hr _ hu).symm.trans (root _ List.mem_cons_self)

theorem Failed.selected (f : Failed q G) (tree : Builds (change q G) t.vertices t.edges)
    (hr : r ∈ t.vertices) (yes : selectEdge q G H t = some e) :
    Reach r (Test.unroll q G t.edges).edges e ∧ fallen H e = true := by
  obtain ⟨a,ha,hit⟩ := Option.bind_eq_some_iff.mp yes
  have start := start_last (t := t) ha
  have memA := start.mem
  obtain ⟨fs,eq⟩ := start
  have incl : pool (recipe q G a) ⊆ (Test.unroll q G t.edges).edges := by
    rw [eq];exact (first_edge q G fs a).2
  have mem := List.mem_of_find?_eq_some hit
  refine ⟨⟨incl mem,?_⟩,List.find?_some hit⟩
  intro S closed
  have attached := recipe_attached f.conn (tree.in_graph memA)
  have part := (attached S (fun _ h => closed _ (incl h))).2 e mem
  have inside := (endpoints tree memA).1
  exact part.trans ((f.unroll tree).joined S closed _ inside _ (List.mem_append_left _ hr))

theorem Parallel.next (par : Parallel q G p H) (cur : Failed q G) (old : Failed p H)
    (tree : Builds (change q G) t.vertices t.edges)
    (marked : Marked (change p H) t)
    (same : Fixed p q (Test.unroll q G t.edges).ids) :
    selectEdge q G H t ≠ none := by
  obtain ⟨a,start,fell⟩ := marked
  have off : items (recipe q G a) ⊆ (Test.unroll q G t.edges).ids := by
    obtain ⟨fs,eq⟩ := start
    rw [eq];exact (first_edge q G fs a).1
  intro no
  rw [selectEdge,start.last,Option.bind_some] at no
  exact par.decreased cur old (tree.in_graph start.mem) fell (same.pull off)
    (List.find?_eq_none.mp no)

theorem Parallel.lift (par : Parallel q G p H) (cur : Failed q G) (old : Failed p H)
    (tree : Builds (change q G) t.vertices t.edges) (hr : r ∈ t.vertices) :
    let us := (Test.unroll q G t.edges).ids
    let z := Test.lift q G H r t
    Labeled q G us ∧ Joins G (t.vertices ++ us) z ∧ z.cost ≤ t.cost + reward * total q.h us ∧
    (Marked (change p H) t → Fixed p q us → Marked H z) := by
  have ready := cur.unroll tree
  obtain ⟨joins,price,mark⟩ := focus_spec (o := selectEdge q G H t)
    (show r < G.n from tree.valid _ hr) ready.inside (ready.spans hr) old.conn par.size
    (fun _ he => cur.selected tree hr he)
  exact ⟨ready.lab,joins,Rat.le_trans price ready.cost,
    fun marked same => mark (par.next cur old tree marked same)⟩

def promote (H : Graph) (r : Nat) (t : Tree) :=
  focus r t.edges (t.edges.find? (fallen H))

theorem promoted (conn : Connected H) (size : H.n = G.n)
    (b : Builds G t.vertices t.edges) (hr : r ∈ t.vertices) :
    Joins G t.vertices (promote H r t) ∧ (promote H r t).cost ≤ t.cost ∧
      (¬ Stable H t.edges → Marked H (promote H r t)) := by
  have span : Metric.Spans [r] t.edges t.vertices := fun S start closed u hu =>
    (b.same_side closed _ hu _ hr).trans (start _ List.mem_cons_self)
  obtain ⟨joined,le,mark⟩ := focus_spec (o := t.edges.find? (fallen H))
    (b.valid _ hr) b.in_graph span conn size (by
      intro e sel
      have mem := List.mem_of_find?_eq_some sel
      exact ⟨⟨mem,fun _ closed => b.same_side closed _ (endpoints b mem).1 _ hr⟩,List.find?_some sel⟩)
  exact ⟨joined,le,fun no => mark (fun neg => no (List.find?_eq_none.mp neg))⟩

end KMST.Test
