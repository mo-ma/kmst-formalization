import KMSTRAM.Unroll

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

theorem Fast.firstOpt {α : Type} {d : α → Data} {xs : ι → List α}
    (list : Fast src x (fun j => row d (xs j))) (s : Space src x) :
    Fast src x (fun j => optional d (xs j).head?) := by
  have find := list.find (list.len s) (fun _ _ => true) (Fast.fixed _ _ (flag (true = true)))
  exact find.congr (by intro j;cases xs j <;> rfl)

theorem Fast.lastOpt {α : Type} {d : α → Data} {xs : ι → List α}
    (list : Fast src x (fun j => row d (xs j))) (s : Space src x) :
    Fast src x (fun j => optional d (xs j).getLast?) :=
  ((list.reverse (list.len s)).firstOpt s).congr (by simp)

theorem GraphRun.fallen (h : GraphRun src x H) (list : Fast src x (fun j => row edge (es j))) :
    Fast src x (fun j => optional edge ((es j).find? (Test.fallen (H j)))) := by
  have sub := h.slots list
  have arg := Fast.id (fun m : Slots es => src m.1) (fun m => .pair (x m.1) (edge (item es m)))
  refine list.find (list.len h.space) (fun j => Test.fallen (H j)) ?_
  exact (Decides.price (arg.snd.snd.snd.price sub.space)
    (sub.data.distance sub.size arg.snd.fst arg.snd.snd.fst)).congr (by simp [Test.fallen])

theorem Fast.focus {opt : ι → Option Edge}
    (list : Fast src x (fun j => row edge (es j))) (s : Space src x)
    (root : Fast src x (fun j => .atom (r j))) (pick : Fast src x (fun j => optional edge (opt j))) :
    Fast src x (fun j => tree (Test.focus (r j) (es j) (opt j))) := by
  let ix (m : Present opt) := m.val
  have arg := Fast.id (fun m : Present opt => src m.val) (fun m => .pair (x m.val) (edge (payloadOf opt m)))
  have room := pick.present s
  have rest := (arg.fst.comp (list.pull ix)).eraseEdge arg.snd room
  exact pick.byOption (fun j o => tree (Test.focus (r j) (es j) o))
    (list.connect s root) ((arg.snd.cons rest (rest.len room)).connect room arg.snd.fst)

theorem GraphRun.promote (h : GraphRun src x H) (root : Fast src x (fun j => .atom (r j)))
    (tr : Fast src x (fun j => tree (a j))) :
    Fast src x (fun j => tree (Test.promote (H j) (r j) (a j))) :=
  tr.snd.focus h.space root (h.fallen tr.snd)

theorem GraphRun.startConnection (h : GraphRun src x H) (data : Fast src x (fun j => connection (c j))) :
    Fast src x (fun j => connection (Test.startConnection (H j) (c j))) :=
  data.fst.pair (h.promote data.fst.fst data.snd)

theorem ScaleRun.selectEdge (h : ScaleRun src x G q M) (old : GraphRun src x H)
    (tr : Fast src x (fun j => tree (a j))) :
    Fast src x (fun j => optional edge (Test.selectEdge (q j) (G j) (H j) (a j))) := by
  let opt j := (a j).edges.getLast?
  let ix (m : Present opt) := m.val
  have last := tr.snd.lastOpt h.space
  have arg := Fast.id (fun m : Present opt => src m.val) (fun m => .pair (x m.val) (edge (payloadOf opt m)))
  have room := last.present h.space
  have trace := (h.reindex ix arg.fst room).recipe arg.snd
  exact last.bind edge (fun j e => (Test.pool (Test.recipe (q j) (G j) e)).find? (Test.fallen (H j)))
    ((old.change ix arg.fst room).fallen (trace.legPool room))

theorem ScaleRun.descend (h : ScaleRun src x G q M) (old : GraphRun src x H)
    (data : Fast src x (fun j => connection (c j))) :
    Fast src x (fun j => connection (Test.descend (q j) (G j) (H j) (c j))) := by
  have bill := h.unroll data.snd.snd
  have path := bill.snd.focus h.space data.fst.fst (h.selectEdge old data.snd)
  exact (data.fst.fst.pair (data.fst.snd.dappend bill.fst h.space)).pair path

end KMST.RAM
