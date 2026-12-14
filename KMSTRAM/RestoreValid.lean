import KMSTRAM.Seed

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Even an unsuccessful guess reconstructs a genuine tree, possibly
too short. This lets the machine implement the driver's validator on
its actual domain by testing the vertex count alone. -/
namespace KMST.RAM
open Metric Driver
set_option autoImplicit false

variable {G : Graph} {vs : List Nat} {es : List Edge} {t : Tree} {k : Nat}

theorem decoded (reg : Region G vs) (pos : 0 < G.n) (v : Nat) : decode vs v < G.n := by
  by_cases h : v < vs.length
  · exact reg.bound h
  rw [decode,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt h)]
  exact pos

theorem path_pool (conn : Connected G) (reg : Region G vs) (pos : 0 < G.n) :
    pool G vs es ⊆ G.oriented := by
  intro e he
  obtain ⟨a,_,mem⟩ := List.mem_flatMap.mp he
  exact (shortest conn (decoded reg pos a.u) (decoded reg pos a.v)).1.input mem

theorem extend_valid (n : Nat) (b : Builds G t.vertices t.edges) (inside : es ⊆ G.oriented) :
    Builds G (extendTree n es t).vertices (extendTree n es t).edges := by
  induction n generalizing es t with
  | zero => exact b
  | succ n ih =>
    rw [extendTree]
    cases h : es.find? (crosses t.vertices) with
    | none => exact b
    | some e =>
      obtain ⟨hin,old,fresh⟩ := orient_spec (inside (List.mem_of_find?_eq_some h)) (List.find?_some h)
      exact ih (t := extend t (orient t.vertices e)) (.attach b hin old fresh)
        (List.Subset.trans List.erase_subset inside)

theorem restore_valid (conn : Connected G) (reg : Region G vs) (pos : 0 < G.n) :
    Builds G (restore G vs k t).vertices (restore G vs k t).edges :=
  extend_valid (k-1) (t := ⟨[decode vs (t.vertices.headD 0)],[]⟩)
    (.start (decoded reg pos _)) (path_pool conn reg pos)

theorem candidate_valid (i : Instance) (P : Plan) (ks : List Key)
    (h : t ∈ P.candidates i.G i.k ks) :
    Builds i.G t.vertices t.edges := by
  obtain ⟨a,_,eq⟩ := List.mem_filterMap.mp h
  rw [Plan.reconstruct] at eq
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact restore_valid i.conn (Metric.region _ _ _) (Nat.lt_of_lt_of_le i.pos i.cap)

theorem candidate_check (i : Instance) (P : Plan) (ks : List Key)
    (h : t ∈ P.candidates i.G i.k ks) : checkTree i.G i.k t = true ↔ t.vertices.length = i.k := by
  rw [checkTree_iff]
  exact ⟨Feasible.quota,fun len => ⟨candidate_valid i P ks h,len⟩⟩

end KMST.RAM
