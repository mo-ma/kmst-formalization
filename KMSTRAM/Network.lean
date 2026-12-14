import KMSTRAM.TwoGraphs

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {u : ι → Input} {B z q : ι → Rat} {b : ι → Bool} {r : ι → Search.Result}
  {a : ι → Tree} {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel}

open Second Purchase

def partData (a : Part) := Data.pair (.atom a.center)
  (.pair (row Data.atom a.nodes) (row edge a.edges))
def parcel (c : Parcel) := Data.pair (partData c.part) (.pair (edge c.link) (row Data.atom c.prior))

variable {e : ι → Edge}

theorem Fast.supports (l : Fast src x (fun j => row parcel (ps j)))
    (key : Fast src x (fun j => edge (e j))) (s : Space src x) :
    Decides src x (fun j => Supports (ps j) (e j)) := by
  let ix (m : Slots ps) := m.1
  have arg := Fast.id (fun m : Slots ps => src m.1)
    (fun m => .pair (x m.1) (parcel (item ps m)))
  have f := arg.fst.comp (key.pull ix)
  have nodes := arg.snd.fst.snd.fst
  have srcIn := Decides.mem f.fst nodes (nodes.len (l.slots s))
  have same := Decides.eq f.snd.fst arg.snd.snd.fst.snd.fst
  exact Decides.any l (l.len s) (fun j p => (e j).u ∈ p.nodes ∧ (e j).v = p.link.v)
    (srcIn.and same)

theorem Fast.alter (key : Fast src x (fun j => edge (e j)))
    (done : Fast src x (fun j => row parcel (ps j)))
    (moving : Fast src x (fun j => row parcel (ds j))) (price : Fraction src x t) (s : Space src x) :
    Fast src x (fun j => edge (Purchase.alter (ps j) (ds j) (t j) (e j))) := by
  have cost := key.snd.snd.price s
  have scaled := (moving.supports key s).select fraction (price.mul cost).run cost.run
  have amt : Fraction src x (fun j => Purchase.amount (ps j) (ds j) (t j) (e j)) :=
    ((done.supports key s).select fraction (Fast.fixed _ _ (fraction 0)) scaled).price s
  have fee := (Decides.priceLE (.const _ _ 0) amt).select fraction amt.run (Fast.fixed _ _ (fraction 0))
  exact key.fst.pair (key.snd.fst.pair fee)

theorem Problem.network (h : Problem src x i) (done : Fast src x (fun j => row parcel (ps j)))
    (moving : Fast src x (fun j => row parcel (ds j))) (price : Fraction src x t) :
    Problem src x (fun j => Purchase.network (i j) (ps j) (ds j) (t j)) := by
  let es j := (i j).G.edges
  let ix (m : Slots es) := m.1
  have list := h.data.fst.snd
  have arg := Fast.id (fun m : Slots es => src m.1)
    (fun m => .pair (x m.1) (edge (item es m)))
  have more := list.map (list.len h.space) edge (fun j => Purchase.alter (ps j) (ds j) (t j))
    (arg.snd.alter (arg.fst.comp (done.pull ix)) (arg.fst.comp (moving.pull ix))
      ((price.pull ix).comp arg.fst) (list.slots h.space))
  have net := list.append (list.len h.space) more (more.len h.space)
  exact ⟨(h.data.fst.fst.pair net).pair h.data.snd,h.order,h.space⟩

theorem Problem.enabled (h : Problem src x i) (l : Fast src x (fun j => row parcel (ps j))) :
    Problem src x (fun j => Purchase.enabled (i j) (ps j)) :=
  h.network l (Fast.nil _ _ parcel) (.const _ _ 0)

theorem Problem.restore (h : Problem src x i) (l : Fast src x (fun j => row parcel (ps j)))
    (b : Fast src x (fun j => tree (a j))) (quota : Counter src x k) :
    Fast src x (fun j => tree (Purchase.restore (i j) (ps j) (a j) (k j))) := by
  let es j := (a j).edges
  have net := h.data.fst.oriented (h.data.fst.snd.len h.space)
  have left := b.snd.filter (b.snd.len h.space) (fun j e => decide (e ∈ (i j).G.oriented)) (by
    let ix (m : Slots es) := m.1
    have arg := Fast.id (fun m : Slots es => src m.1)
      (fun m => .pair (x m.1) (edge (item es m)))
    exact (Decides.memEdge arg.snd (arg.fst.comp (net.pull ix)) (b.snd.slots h.space)).congr
      (by simp [ix,es]))
  have arg := Fast.id (fun m : Slots ps => src m.1) (fun m => .pair (x m.1) (parcel (item ps m)))
  have right := l.dflatMap h.space (fun _ => edge) (fun _ => Parcel.edges)
    (Fast.cons (a := fun m : Slots ps => (item ps m).link) arg.snd.snd.fst arg.snd.fst.snd.snd
      (arg.snd.fst.snd.snd.len (l.slots h.space)))
  have all := left.append (left.len h.space) right (right.len h.space)
  exact all.extract (all.len h.space) quota.run quota.bound h.data.snd.fst

end KMST.RAM
