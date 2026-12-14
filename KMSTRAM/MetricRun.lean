import KMSTRAM.GridRun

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

variable {s : ι → SweepJob} {a₀ : ι → Test.Slot} {o : ι → PrizeFlow.Labels}

theorem Problem.rootScan (h : Problem src x i)
    (height : Fast src x (fun j => heights (i j).G.n (l j))) :
    Fast src x (fun j => optional Data.atom (Test.rootScan (i j) (l j))) := by
  let vs j := (i j).vertices
  let ix (m : Slots vs) := m.1
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have a := (h.pull ix).comp arg.fst (h.vertices.slots h.space)
  have val := ((arg.fst.comp (height.pull ix)).heightAt a.order arg.snd
    (fun m => List.mem_range.mp (item_mem vs m))).price a.space
  have dist := a.graphRun.data.distance a.graphRun.size a.data.snd.fst arg.snd
  have hit := (Decides.price (Fraction.const _ _ 0) val).and
    (Decides.priceLE dist ((Fraction.const _ _ explicit.alpha).mul val))
  refine h.vertices.find (h.vertices.len h.space) (fun j => Test.rootHit (i j) (l j)) ?_
  exact hit.congr (by simp [Test.rootHit,ix,vs])

theorem Problem.rootConnection (h : Problem src x i) (vtx : Fast src x (fun j => .atom (v j))) :
    Fast src x (fun j => connection (Test.rootConnection (i j) (v j))) := by
  have root := h.data.snd.fst
  have path := h.graphRun.data.path h.graphRun.size root vtx
  exact (root.pair vtx.one).pair (path.connect h.space root)

def atShift (a : Input) (t : Nat) (l : PrizeFlow.Labels) (n : Nat) :=
  Bit.afterSlots a.root l ((Test.grid (Test.precision a.G) Test.period t).take n) a.G

theorem graphAtShift {D N : ι → Nat}
    (ord : Bound src (fun j => (i j).G.n)) (cap : Bound src D)
    (bc : ∀ j, Bit.Controlled (N j) (D j) (i j) (l j))
    (lt : ∀ j, k j < Test.period) (num : ι → Nat) :
    GraphSize src (fun j => atShift (i j) (k j) (l j) (num j)) := by
  have ok j := bc j (k j) (lt j) _ (List.take_prefix (num j) _)
  exact ⟨ord.mono (fun _ => Nat.le_of_eq (Bit.after_size _ _ _ _).1),
    cap.mono (fun j => (ok j).2.2.1),D,cap,fun j => (ok j).2.2.2.1⟩

structure MetricRun (src : ι → List Nat) (x : ι → Data) (i : ι → Input)
    (o l : ι → PrizeFlow.Labels) : Prop extends Problem src x i where
  now : Fast src x (fun j => heights (i j).G.n (l j))
  prior : Fast src x (fun j => heights (i j).G.n (o j))
  conn : ∀ j, Connected (i j).G
  zero : ∀ j, l j (i j).root = 0
  prev : ∀ j, o j (i j).root = 0
  reject : ∀ j, Test.Rejected (i j) (o j)
  size : ∃ (N D : ι → Nat), Bound src D ∧
    ∀ j, Bit.Controlled (N j) (D j) (i j) (o j) ∧ Bit.Controlled (N j) (D j) (i j) (l j)

namespace MetricRun
variable (h : MetricRun src x i o l)
include h

theorem change (ix : κ → ι) {arg : κ → Data}
    (prev : Fast (fun j => src (ix j)) arg (fun j => x (ix j))) (s : Space (fun j => src (ix j)) arg) :
    MetricRun (fun j => src (ix j)) arg (fun j => i (ix j)) (fun j => o (ix j)) (fun j => l (ix j)) := by
  obtain ⟨N,D,b,ok⟩ := h.size
  exact ⟨(h.toProblem.pull ix).comp prev s,prev.comp (h.now.pull ix),prev.comp (h.prior.pull ix),
    fun j => h.conn (ix j),fun j => h.zero (ix j),fun j => h.prev (ix j),fun j => h.reject (ix j),
    fun j => N (ix j),fun j => D (ix j),b.pull ix,fun j => ok (ix j)⟩

theorem singleShift (shift : Counter src x k) (lt : ∀ j, k j < Test.period) :
    Fast src x (fun j => optional connection (Test.sweep (i j).root (l j) (o j)
      (Test.grid (Test.precision (i j).G) Test.period (k j)) (i j).G (i j).G)) := by
  let grid j := Test.grid (Test.precision (i j).G) Test.period (k j)
  have valid j := Test.grid_valid (Test.precision (i j).G) (k j) Test.period_ge
  let work (j : ι) : SweepJob :=
    ⟨(i j).G,(i j).root,l j,o j,grid j,h.conn j,(i j).validRoot,h.zero j,h.prev j,
      (h.reject j).2 _ (lt j),valid j,Test.ordered (valid j) (Test.grid_spaced _ _ Test.period_ge)⟩
  have run := h.graphRun.precision.grid Test.period (Nat.le_trans (by decide : 1 ≤ 2) Test.period_ge)
    shift h.space
  obtain ⟨N,D,b,ok⟩ := h.size
  apply SweepRun.sweep (s := work) (M := Test.gridCap Test.period)
  refine ⟨h.graphRun,h.data.snd.fst,h.now,h.prior,run,fun _ _ ha => Nat.le_of_eq (Bit.grid_cap ha),?_⟩
  intro κ ix num
  exact ⟨graphAtShift (i := fun m => i (ix m)) (N := fun m => N (ix m)) (l := fun m => l (ix m))
    (k := fun m => k (ix m)) (h.order.pull ix) (b.pull ix) (fun m => (ok (ix m)).2)
      (fun m => lt (ix m)) num,
    graphAtShift (i := fun m => i (ix m)) (N := fun m => N (ix m)) (l := fun m => o (ix m))
    (k := fun m => k (ix m)) (h.order.pull ix) (b.pull ix) (fun m => (ok (ix m)).1)
      (fun m => lt (ix m)) num⟩

theorem shifts : Fast src x (fun j => optional connection (Test.shifts (i j) (o j) (l j))) := by
  let xs (_ : ι) := List.range Test.period
  let ix (m : Slots xs) := m.1
  let env (m : Slots xs) := Data.pair (x m.1) (.atom (item xs m))
  have arg := Fast.id (fun m : Slots xs => src m.1) env
  have list : Fast src x (fun j => row Data.atom (xs j)) :=
    (Fast.const src x Test.period).range (Bound.const _ Test.period)
  have lt (m : Slots xs) : item xs m < Test.period := List.mem_range.mp (item_mem xs m)
  have shift : Counter (fun m : Slots xs => src m.1) env (item xs) :=
    ⟨arg.snd,(Bound.const _ Test.period).mono (fun m => Nat.le_of_lt (lt m))⟩
  exact list.findSome h.space connection (fun j k => Test.sweep (i j).root (l j) (o j)
    (Test.grid (Test.precision (i j).G) Test.period k) (i j).G (i j).G)
      ((h.change ix arg.fst (list.slots h.space)).singleShift shift lt)

theorem test : Fast src x (fun j => optional connection (Test.metricTest (i j) (o j) (l j))) := by
  let hit j := Test.rootScan (i j) (l j)
  let ix (m : Present hit) := m.val
  have scan := h.rootScan h.now
  have arg := Fast.id (fun m : Present hit => src m.val) (fun m => .pair (x m.val) (.atom (payloadOf hit m)))
  have a := (h.toProblem.pull ix).comp arg.fst (scan.present h.space)
  exact scan.byOption (fun j result => optional connection (match result with
    | some v => some (Test.rootConnection (i j) v)
    | none => Test.shifts (i j) (o j) (l j))) h.shifts (a.rootConnection arg.snd).some

end MetricRun
end KMST.RAM
