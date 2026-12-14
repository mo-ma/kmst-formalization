import KMSTRAM.Minimum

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

structure GraphRun (src : ι → List Nat) (x : ι → Data) (G : ι → Graph) : Prop where
  data : Fast src x (fun j => graph (G j))
  order : Bound src (fun j => (G j).n)
  space : Space src x

theorem Problem.graphRun (h : Problem src x i) : GraphRun src x (fun j => (i j).G) :=
  ⟨h.data.fst,h.order,h.space⟩

theorem GraphRun.size (h : GraphRun src x G) : GraphSize src G :=
  h.data.bounds h.space h.order

theorem GraphRun.count (h : GraphRun src x G) : Counter src x (fun j => (G j).n) :=
  ⟨h.data.fst,h.order⟩

theorem GraphRun.vertices (h : GraphRun src x G) :
    Fast src x (fun j => row Data.atom (List.range (G j).n)) := h.data.fst.range h.order

theorem GraphRun.change (h : GraphRun src x G) (ix : κ → ι) {arg : κ → Data}
    (prev : Fast (fun j => src (ix j)) arg (fun j => x (ix j))) (s : Space (fun j => src (ix j)) arg) :
    GraphRun (fun j => src (ix j)) arg (fun j => G (ix j)) :=
  ⟨prev.comp (h.data.pull ix),h.order.pull ix,s⟩

theorem GraphRun.slots (h : GraphRun src x G) {α : Type} {l : ι → List α} {e : α → Data}
    (b : Fast src x (fun j => row e (l j))) :
    GraphRun (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (e (item l m)))
      (fun m => G m.1) :=
  h.change (fun m : Slots l => m.1) (Fast.id _ _).fst (b.slots h.space)

theorem GraphRun.paths (h : GraphRun src x G) :
    Fast src x (fun j => row pathData (Test.paths (G j))) := by
  let vs j := List.range (G j).n
  let ws (m : Slots vs) := vs m.1
  have arg := Fast.id (fun u : Slots ws => src u.1.1)
    (fun u => .pair (.pair (x u.1.1) (.atom (item vs u.1))) (.atom (item ws u)))
  have sub := h.slots h.vertices
  have inner := sub.slots sub.vertices
  refine h.vertices.dflatMap h.space (fun _ => pathData)
    (fun j v => (vs j).map (Metric.path (G j) v)) ?_
  exact sub.vertices.map (sub.vertices.len sub.space) pathData
    (fun m => Metric.path (G m.1) (item vs m)) (inner.data.path inner.size arg.fst.snd arg.snd)

theorem Fast.flatten {α : Type} {e : α → Data} {l : ι → List (List α)}
    (h : Fast src x (fun j => row (row e) (l j))) (s : Space src x) :
    Fast src x (fun j => row e (l j).flatten) := by
  have run := h.dflatMap s (fun _ => e) (fun _ => _root_.id) (by exact (Fast.id _ _).snd)
  exact run.congr (by simp)

theorem Decides.subset (l : Fast src x (fun j => row Data.atom (us j)))
    (r : Fast src x (fun j => row Data.atom (vs j))) (s : Space src x) :
    Decides src x (fun j => us j ⊆ vs j) := by
  let ix (m : Slots us) := m.1
  have arg := Fast.id (fun m : Slots us => src m.1) (fun m => .pair (x m.1) (.atom (item us m)))
  have test := Decides.mem arg.snd (arg.fst.comp (r.pull ix)) ((r.len s).pull ix)
  exact (Decides.dall l s (fun j u => u ∈ vs j) test).congr
    (by intro j;exact ⟨fun p _ => p _,fun p _ => @p _⟩)

theorem Fast.connect (list : Fast src x (fun j => row edge (es j)))
    (s : Space src x) (root : Fast src x (fun j => .atom (r j))) :
    Fast src x (fun j => tree (Test.connect (r j) (es j))) := by
  have len := list.len s
  have run := list.extract len (list.length.succ len) (len.add (Bound.const _ 1)) root
  exact run.congr (by intro j;simp [Test.connect,Metric.extract])

theorem Fast.treeCost (b : Fast src x (fun j => tree (a j))) (s : Space src x) :
    Fraction src x (fun j => (a j).cost) :=
  b.snd.total s (fun _ => Edge.weight) (by exact (Fast.id _ _).snd.snd.snd)

end KMST.RAM
