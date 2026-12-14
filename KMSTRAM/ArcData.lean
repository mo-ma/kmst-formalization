import KMSTRAM.ParcelScan

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {g : ι → Moving.Segment} {a : ι → Moving.Slot} {d : ι → Moving.Draft}
  {l : ι → List Moving.Slot} {arc : ι → Moving.Arc} {e : ι → Edge}
  {z w : ι → Rat} {b : ι → Search.Result}

open Moving (Segment Draft Slot)

def arcData (a : Moving.Arc) := Data.pair (edge a.edge) (form a.fee)
def toArc : Slot → Option Moving.Arc
  | .edge a => some a
  | .payer _ => none
def slotData (a : Slot) := Data.pair (resource (a.eval 0)) (optional arcData (toArc a))
def draftData (n : Nat) (d : Draft) :=
  Data.pair (history n d.body) (row arcData d.taken)

structure SegmentRun (src : ι → List Nat) (x : ι → Data) (g : ι → Segment) : Prop where
  input : Problem src x (fun j => (g j).input)
  done : Fast src x (fun j => row parcel (g j).done)
  moving : Fast src x (fun j => row parcel (g j).moving)

theorem SegmentRun.space (h : SegmentRun src x g) : Space src x := h.input.space

theorem SegmentRun.change (h : SegmentRun src x g) (ix : κ → ι) {arg : κ → Data}
    (prev : Fast (fun j => src (ix j)) arg (fun j => x (ix j))) (s : Space (fun j => src (ix j)) arg) :
    SegmentRun (fun j => src (ix j)) arg (fun j => g (ix j)) :=
  ⟨(h.input.pull ix).comp prev s,prev.comp (h.done.pull ix),prev.comp (h.moving.pull ix)⟩

theorem SegmentRun.atFee (h : SegmentRun src x g) (price : Fraction src x t) :
    Problem src x (fun j => (g j).atFee (t j)) := h.input.network h.done h.moving price

theorem Fast.arcEval (h : Fast src x (fun j => arcData (arc j)))
    (sample : Fraction src x t) (s : Space src x) :
    Fast src x (fun j => edge ((arc j).eval (t j))) := by
  have val := h.snd.eval sample s
  have fee := (Decides.priceLE (.const _ _ 0) val).select fraction val.run (Fast.fixed _ _ (fraction 0))
  exact h.fst.fst.pair (h.fst.snd.fst.pair fee)

theorem Fast.plainArc (key : Fast src x (fun j => edge (e j))) :
    Fast src x (fun j => arcData (Moving.plain (e j))) :=
  key.pair (key.snd.snd.pair (Fast.fixed _ _ (fraction 0)))

theorem SegmentRun.copy (h : SegmentRun src x g) (key : Fast src x (fun j => edge (e j))) :
    Fast src x (fun j => arcData (Moving.copy (g j) (e j))) := by
  have free := h.done.supports key h.space
  have scale := h.moving.supports key h.space
  have zero := Fast.fixed src x (fraction 0)
  refine (free.branch (key.pair (zero.pair zero))
    (scale.branch (key.pair (zero.pair key.snd.snd)) key.plainArc)).congr ?_
  intro j
  dsimp only [Moving.copy]
  split
  · rfl
  · split <;> rfl

theorem SegmentRun.arcs (h : SegmentRun src x g) :
    Fast src x (fun j => row arcData (Moving.arcs (g j))) := by
  let es j := (g j).input.G.edges
  let ix (m : Slots es) := m.1
  have list := h.input.data.fst.snd
  have len := list.len h.space
  have arg := Fast.id (fun m : Slots es => src m.1)
    (fun m => .pair (x m.1) (edge (item es m)))
  have l := list.map len arcData (fun _ => Moving.plain) arg.snd.plainArc
  have r := list.map len arcData (fun j => Moving.copy (g j))
    ((h.change ix arg.fst (list.slots h.space)).copy arg.snd)
  exact l.append (l.len h.space) r (r.len h.space)

theorem SegmentRun.slots (h : SegmentRun src x g) :
    Fast src x (fun j => row slotData (Moving.slots (g j))) := by
  let ls j := Moving.arcs (g j)
  have arg := Fast.id (fun m : Slots ls => src m.1) (fun m => .pair (x m.1) (arcData (item ls m)))
  have fee := arg.snd.arcEval (.const _ _ 0) (h.arcs.slots h.space)
  have l := h.arcs.map (h.arcs.len h.space) slotData (fun _ => Slot.edge)
    (((Fast.const _ _ 1).pair fee).pair ((Fast.const _ _ 1).pair arg.snd))
  have vs := h.input.vertices
  have r := vs.map (vs.len h.space) slotData (fun _ => Slot.payer)
    (by exact ((Fast.const _ _ 0).pair (Fast.id _ _).snd).pair (Fast.fixed _ _ (optional arcData none)))
  exact l.append (l.len h.space) r (r.len h.space)

theorem SegmentRun.cap (h : SegmentRun src x g) (key : Fast src x (fun j => slotData (a j))) :
    Fast src x (fun j => form ((a j).cap (g j))) := by
  have opt := key.snd.optMap form (fun _ => Moving.Arc.fee)
    (by exact (Fast.id _ _).snd.snd)
  have price := opt.defaultVal (a := fun j => (g j).price) h.input.price.constantForm
  exact price.congr (by intro j;cases a j <;> rfl)

end KMST.RAM
