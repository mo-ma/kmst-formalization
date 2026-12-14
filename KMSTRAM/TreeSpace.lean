import KMSTRAM.FocusRun

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {G H : ι → Graph} {M : Nat} {us vs : ι → List Nat} {v r : ι → Nat}
  {a : ι → Tree} {es : ι → List Edge} {q : ι → KMST.Test.Scale}
  {E : ι → PrizeFlow.Set} {c : ι → PrizeFlow.Connection} {l : ι → PrizeFlow.Labels}

theorem GraphSize.foot (h : GraphSize src G) : Foot src (fun j => graph (G j)) := by
  obtain ⟨d,cap,ok⟩ := h.prices
  exact (Foot.atom _ _).pair (Foot.edges cap h.edges
    (fun j _ he => ok j _ (List.mem_append_left _ he)))

theorem GraphSize.treeFoot (h : GraphSize src G)
    (valid : ∀ j, Builds (G j) (a j).vertices (a j).edges) :
    Foot src (fun j => tree (a j)) := by
  obtain ⟨d,cap,ok⟩ := h.prices
  have len : Bound src (fun j => (a j).vertices.length) := by
    refine h.vertices.mono ?_
    intro j
    have sub : (a j).vertices ⊆ List.range (G j).n :=
      fun _ hv => List.mem_range.mpr ((valid j).valid _ hv)
    simpa using length_subset (valid j).distinct sub
  have count : Bound src (fun j => (a j).edges.length) :=
    len.mono (fun j => by rw [(valid j).count];exact Nat.le_succ _)
  exact (Foot.nats len).pair (Foot.edges cap count (fun j _ he => ok j _ ((valid j).in_graph he)))

theorem GraphSize.connectionFoot (h : GraphSize src G)
    (valid : ∀ j, Test.Joins (G j) (c j).ends.nodes (c j).path)
    (nd : ∀ j, (c j).ends.nodes.Nodup) :
    Foot src (fun j => connection (c j)) := by
  have len : Bound src (fun j => (c j).ends.rest.length) := by
    refine h.vertices.mono ?_
    intro j
    have sub : (c j).ends.rest ⊆ List.range (G j).n :=
      fun _ hv => List.mem_range.mpr ((valid j).1.valid _ ((valid j).2 (List.mem_cons_of_mem _ hv)))
    simpa using length_subset (List.nodup_cons.mp (nd j)).2 sub
  exact ((Foot.atom _ _).pair (Foot.nats len)).pair (h.treeFoot (fun j => (valid j).1))

theorem Foot.opt {α : Type} {d : α → Data} {o : ι → Option α}
    (h : Foot (fun j : Present o => src j.val) (fun j => d (payloadOf o j))) :
    Foot src (fun j => optional d (o j)) := by
  obtain ⟨p,hp,le⟩ := h
  refine ⟨_,hp.add (.fixed 2),?_⟩
  intro j
  dsimp only
  cases eq : o j with
  | none => exact Nat.le_add_left _ _
  | some a =>
    let u : Present o := ⟨j,by simp [eq]⟩
    have e : payloadOf o u = a := Option.some.inj ((payload_eq o u).symm.trans eq)
    have bound := le u
    dsimp only at bound
    rw [e] at bound
    simp only [optional,cells,Nat.zero_add]
    exact Nat.add_le_add_right bound 2

end KMST.RAM
