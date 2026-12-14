import KMSTRAM.RollSize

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

theorem Foot.arcDataSize (h : Space src (fun j => arcData (arc j))) :
    Foot src (fun j => arcData (arc j)) := by
  have arg := Fast.id src (fun j => arcData (arc j))
  have edgeFee := Foot.price (arg.fst.snd.snd.price h).size
  have base := Foot.price (arg.snd.fst.price h).size
  have slope := Foot.price (arg.snd.snd.price h).size
  exact ((Foot.atom _ _).pair ((Foot.atom _ _).pair edgeFee)).pair (base.pair slope)

namespace SegmentRun

abbrev Rounds (g : ι → Segment) := Steps (fun j => 2*(g j).input.G.n)
def visited (g : ι → Segment) (t : ι → Rat) (l : Rounds g) :=
  Roll.state (g l.1) (t l.1) l.2.val

def before (x : ι → Data) (g : ι → Segment) (t : ι → Rat) (l : Rounds g) :=
  Data.pair (x l.1) (draftData (g l.1).input.G.n (visited g t l))

theorem digits (r : SegmentRun src x g) :
    Counter src x (fun j => Moving.digitsFor (g j)) :=
  r.input.precision r.input.price.constantForm (q := fun _ => .constant 0)
    (Fast.fixed _ _ (form (.constant 0)))

theorem allowance (r : SegmentRun src x g) : Bound src (fun j => Moving.allowance (g j)) := by
  have len := r.slots.len r.space
  exact r.input.events.add (len.add (len.pow 2))

theorem stage (r : SegmentRun src x g) (sample : Fraction src x t) :
    Roll (fun l : Rounds g => src l.1) (before x g t)
      (fun l => g l.1) (fun l => t l.1) (visited g t) := by
  let ix (l : Rounds g) := l.1
  have arg := Fast.id (fun l : Rounds g => src l.1) (before x g t)
  have ct : Bound (fun l : Rounds g => src l.1) (fun l => l.2.val) :=
    (r.input.limit.bound.pull ix).mono (fun l => Nat.le_of_lt l.2.isLt)
  have net := r.atFee (.const _ _ 0)
  have bound := net.data.fst.bounds r.space net.order
  have size (l : Rounds g) : Roll.Size (g l.1) l.2.val (visited g t l) :=
    Roll.size _ _ _ (Nat.le_of_lt l.2.isLt)
  have hist := Foot.history (i := fun l : Rounds g => (g l.1).atFee 0)
    (h := fun l => (visited g t l).body) (bound.pull ix) ct
    ((r.digits.bits r.input.orderRun).bound.pull ix) (fun l => (size l).past)
  let ls (l : Rounds g) := (visited g t l).taken
  let index (m : Slots ls) := m.1.1
  have len : Bound (fun l : Rounds g => src l.1) (fun l => (ls l).length) :=
    ct.mono (fun l => (size l).count)
  have mem := (r.arcs.pull index).memberSpace (a := item ls) (r.space.pull index)
    (fun m => (size m.1).inside (item_mem ls m))
  have edges := Foot.list (e := arcData) len (Foot.arcDataSize (arc := item ls) mem.snd)
  have s : Space (fun l : Rounds g => src l.1) (before x g t) :=
    (r.space.pull ix).extend (hist.pair edges)
  exact ⟨r.change ix arg.fst s,(sample.pull ix).comp arg.fst,arg.snd⟩

end SegmentRun
end KMST.RAM
