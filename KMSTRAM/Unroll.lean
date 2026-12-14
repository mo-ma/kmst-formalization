import KMSTRAM.Recovery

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

variable {b d : ι → Test.Block} {bs cs : ι → Test.Chain} {rs : ι → List Test.Chain}
  {w : ι → Nat}
variable {as : ι → List Test.Leg} {a₁ : ι → Test.Leg} {e : ι → Edge} {z : ι → Test.Recovery}

def bundleData (b : Test.Bundle) := Data.pair (row Data.atom b.ids) (row edge b.edges)

theorem unroll_size (q : Test.Scale) (G : Graph) (es : List Edge) :
    (Test.unroll q G es).ids.length ≤ (es.flatMap (fun e => Test.items (Test.recipe q G e))).length ∧
    (Test.unroll q G es).edges.length ≤ (es.flatMap (fun e => Test.pool (Test.recipe q G e))).length := by
  induction es with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons e es ih =>
    have step := recover_size (Test.recipe q G e) (Test.unroll q G es).ids
    simp only [Test.unroll,Test.reclaim,List.length_append,List.flatMap_cons]
    exact ⟨Nat.add_le_add step.1 ih.1,Nat.add_le_add step.2 ih.2⟩

theorem ScaleRun.unroll (h : ScaleRun src x G q M) (list : Fast src x (fun j => row edge (es j))) :
    Fast src x (fun j => bundleData (Test.unroll (q j) (G j) (es j))) := by
  let ix (m : Slots es) := m.1
  let old (m : Slots es) := Test.unroll (q m.1) (G m.1) (after es m)
  let inp (m : Slots es) := Data.pair (x m.1) (edge (item es m))
  let env (m : Slots es) := Data.pair (x m.1)
    (.pair (row edge (item es m :: after es m)) (bundleData (old m)))
  have arg := Fast.id (fun m : Slots es => src m.1) env
  have base := Fast.id (fun m : Slots es => src m.1) inp
  have sub := h.each list
  have plan := sub.recipe base.snd
  have allIds := list.dflatMap h.space (fun _ => Data.atom)
    (fun j e => Test.items (Test.recipe (q j) (G j) e)) (plan.legItems sub.space)
  have allEdges := list.dflatMap h.space (fun _ => edge)
    (fun j e => Test.pool (Test.recipe (q j) (G j) e)) (plan.legPool sub.space)
  have l : Bound (fun m : Slots es => src m.1) (fun m => (old m).ids.length) :=
    ((allIds.len h.space).pull ix).mono (fun m => Nat.le_trans (unroll_size _ _ _).1
      (flat_suffix es m (fun e => Test.items (Test.recipe (q m.1) (G m.1) e))))
  have r : Bound (fun m : Slots es => src m.1) (fun m => (old m).edges.length) :=
    ((allEdges.len h.space).pull ix).mono (fun m => Nat.le_trans (unroll_size _ _ _).2
      (flat_suffix es m (fun e => Test.pool (Test.recipe (q m.1) (G m.1) e))))
  let tmp (m : Slots es) := (inp m).pair (row Data.atom (old m).ids)
  have data := Fast.id (fun m : Slots es => src m.1) tmp
  have room := sub.space.extend (Foot.nats l)
  have claim := (data.fst.comp plan).recover data.snd room
  have head := arg.snd.fst.uncons.fst
  have tl := arg.snd.snd
  have paid := ((arg.fst.pair head).pair tl.fst).comp claim
  refine list.suffix (list.len h.space) (fun j l => bundleData (Test.unroll (q j) (G j) l))
    (Fast.fixed _ _ (bundleData ⟨[],[]⟩)) ?_
  exact (paid.fst.append (claim.fst.len room) tl.fst l).pair
    (paid.snd.fst.append (claim.snd.fst.len room) tl.snd r)

end KMST.RAM
