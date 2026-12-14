import KMST.Second.Driver

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A symbolic edge has fixed endpoints and an affine fee. The moving
copy is indexed separately from its ordinary parallel edge, even at
the parameter where the two lengths coincide. -/
namespace KMST.Moving
open Growth Search Param

structure Segment where
  input : Input
  done : List Purchase.Parcel
  moving : List Purchase.Parcel

def Segment.atFee (g : Segment) (x : Rat) := Purchase.network g.input g.done g.moving x
def Segment.price (g : Segment) := Form.constant g.input.price

structure Arc where
  edge : Edge
  fee : Form
  nonneg : ∀ x : Rat, 0 ≤ x → 0 ≤ fee.eval x

def Arc.eval (a : Arc) (x : Rat) : Edge :=
  ⟨a.edge.u,a.edge.v,if 0 ≤ a.fee.eval x then a.fee.eval x else 0,by split <;> grind⟩

def plain (e : Edge) : Arc :=
  ⟨e,Form.constant e.weight,by intro x _;rw [eval_constant];exact e.nonneg⟩

def copy (g : Segment) (e : Edge) : Arc :=
  if Purchase.Supports g.done e then ⟨e,Form.constant 0,by intro _ _;rw [eval_constant];exact Rat.le_refl⟩
  else if Purchase.Supports g.moving e then
    ⟨e,⟨0,e.weight⟩,by
      intro x nn
      simp only [Form.eval,Rat.zero_add];exact Rat.mul_nonneg e.nonneg nn⟩
  else plain e

def arcs (g : Segment) := g.input.G.edges.map plain ++ g.input.G.edges.map (copy g)

inductive Slot where
  | edge (a : Arc)
  | payer (v : Nat)

def Slot.eval (x : Rat) : Slot → Resource
  | .edge a => .edge (a.eval x)
  | .payer v => .payer v

def Slot.cap (g : Segment) : Slot → Form
  | .edge a => a.fee
  | .payer _ => g.price

def Slot.meter (g : Segment) (a : Slot) := (a.eval 0).meter g.input

def slots (g : Segment) := (arcs g).map Slot.edge ++ g.input.vertices.map Slot.payer

structure Draft where
  body : History
  taken : List Arc

def init : Draft := ⟨start,[]⟩

def Draft.eval (h : Draft) (x : Rat) :=
  {h.body.eval x with recorded := h.taken.map (fun a : Arc => a.eval x)}

def crew (g : Segment) (x : Rat) (h : Draft) := Param.active g.input g.price x h.body
def group (g : Segment) (x : Rat) (h : Draft) := sites h.body (crew g x h)
def slackLine (g : Segment) (h : Draft) (a : Slot) :=
  (a.cap g).minus (amount h.body.trace (a.meter g))
def waitLine (g : Segment) (h : Draft) (ls : List Nat) (a : Slot) :=
  if rate (sites h.body ls) (a.meter g) = 2 then (slackLine g h a).half else slackLine g h a

variable {g : Segment} {h : Draft} {x y : Rat} {a : Slot}

theorem fee_ok (a : Arc) (nn : 0 ≤ x) : (a.eval x).weight = a.fee.eval x :=
  if_pos (a.nonneg x nn)

theorem plain_eval (e : Edge) (x : Rat) : (plain e).eval x = e := by
  simp [Arc.eval,plain,e.nonneg]

theorem copy_eval (g : Segment) (e : Edge) (x : Rat) :
    (copy g e).eval x = Purchase.alter g.done g.moving x e := by
  by_cases hd : Purchase.Supports g.done e
  · simp [copy,hd,Arc.eval,Purchase.alter,Purchase.amount]
  by_cases hm : Purchase.Supports g.moving e
  · simp [copy,hd,hm,Arc.eval,Purchase.alter,Purchase.amount,Form.eval,Rat.zero_add,Rat.mul_comm]
  · simp [copy,hd,hm,plain_eval,Purchase.alter,Purchase.amount,e.nonneg]

theorem arc_list (g : Segment) (x : Rat) :
    (g.atFee x).G.edges = (arcs g).map (fun a => a.eval x) := by
  simp only [arcs,List.map_append,List.map_map,Function.comp_def,plain_eval,copy_eval]
  change _ = g.input.G.edges.map id ++ _
  rw [List.map_id]; rfl

theorem resources (g : Segment) (x : Rat) :
    (g.atFee x).resources = (slots g).map (Slot.eval x) := by
  simp only [Input.resources,arc_list,slots,List.map_append,List.map_map]
  rfl

theorem constant_price (g : Segment) (x : Rat) : 0 ≤ g.price.eval x := by
  rw [Segment.price,eval_constant];exact g.input.priceNonneg

theorem leader_eq (g : Segment) (h : Draft) (x : Rat) :
    leaders (g.atFee x) (h.eval x) = crew g x h := by
  have eq : point g.input g.price x = g.input := by
    simp [point,Segment.price,g.input.priceNonneg]
  rw [crew,Param.active,eq];rfl

theorem batch_eq (g : Segment) (h : Draft) (x : Rat) :
    batch (g.atFee x) (h.eval x) = group g x h := by
  rw [batch,leader_eq];rfl

theorem meter_eq (g : Segment) (x : Rat) (a : Slot) :
    (a.eval x).meter (g.atFee x) = a.meter g := by cases a <;> rfl

theorem slack_eq (g : Segment) (h : Draft) (a : Slot) (nn : 0 ≤ x) :
    (slackLine g h a).eval x = slack (g.atFee x) (h.eval x).trace (a.eval x) := by
  rw [slackLine,eval_minus,amount_eval,slack,meter_eq]
  cases a with
  | edge e => simp only [Slot.cap,Slot.eval,Resource.cap,fee_ok e nn];rfl
  | payer v => rw [Slot.cap,Segment.price,eval_constant];rfl

def advance (g : Segment) (x : Rat) (h : Draft) (a : Slot) : Draft :=
  let ls := crew g x h
  ⟨Param.advance h.body ls (a.eval 0) (waitLine g h ls a),
    match a with
    | .edge e => e :: h.taken
    | .payer _ => h.taken⟩

theorem advance_eval (a : Slot) (same : crew g x h = crew g y h) :
    (advance g x h a).eval y = step (g.atFee y) (h.eval y)
      ⟨a.eval y,(waitLine g h (crew g x h) a).eval y⟩ := by
  rw [step,batch,leader_eq,← same]
  simp only [advance,Draft.eval,Param.advance,History.eval,realize,List.map_append,
    List.map_map,List.map_cons,Interval.eval,extend,sites]
  cases a <;> rfl

end KMST.Moving
