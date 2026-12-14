import KMSTRAM.ChangeRun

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

def legData (a : Test.Leg) :=
  Data.pair (.pair (.atom a.src) (.atom a.dst)) (.pair (row Data.atom a.labels) (row edge a.edges))

def legPair (G : Graph) (u : Test.Block × Nat) :=
  [Test.blockLeg G u.1,Test.travel G u.1.dst u.2]

theorem journey_eq (G : Graph) (x y : Nat) (bs : Test.Chain) :
    Test.journey G y bs x = Test.travel G x (arrival bs y) :: (stops y bs).flatMap (legPair G) := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => rw [Test.journey,ih];rfl

theorem Fast.one {α : Type} {d : α → Data} {u : ι → α} (h : Fast src x (fun j => d (u j))) :
    Fast src x (fun j => row d [u j]) :=
  h.cons (Fast.nil _ _ d) (Bound.const _ 0)

theorem GraphRun.travel (h : GraphRun src x G)
    (start : Fast src x (fun j => .atom (v j))) (dst : Fast src x (fun j => .atom (w j))) :
    Fast src x (fun j => legData (Test.travel (G j) (v j) (w j))) :=
  (start.pair dst).pair ((Fast.nil _ _ Data.atom).pair (h.data.path h.size start dst))

theorem ScaleRun.journey (h : ScaleRun src x G q M)
    (list : Fast src x (fun j => chainData (bs j))) (sub : ∀ j, bs j ⊆ Test.blocks (q j) (G j))
    (start : Fast src x (fun j => .atom (v j))) (dst : Fast src x (fun j => .atom (w j))) :
    Fast src x (fun j => row legData (Test.journey (G j) (w j) (bs j) (v j))) := by
  let xs j := stops (w j) (bs j)
  have front := h.travel start (list.arrival (list.len h.space) dst)
  have rest := list.stops h.space dst
  have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (stopData (item xs m)))
  have a := h.each rest
  have blk := arg.snd.fst
  have tr := a.blockTree blk (fun m => sub m.1 (stop_mem (item_mem xs m)))
  have first : Fast (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (stopData (item xs m)))
      (fun m => legData (Test.blockLeg (G m.1) (item xs m).1)) :=
    (blk.fst.pair blk.snd.fst).pair (blk.snd.snd.pair tr.snd)
  have last := a.travel blk.snd.fst arg.snd.snd
  have all := rest.dflatMap h.space (fun _ => legData) (fun j => legPair (G j))
    (first.cons last.one (Bound.const _ 1))
  exact (front.cons all (all.len h.space)).congr (fun j => congrArg (row legData) (journey_eq _ _ _ _).symm)

theorem ScaleRun.optimized (h : ScaleRun src x G q M)
    (start : Fast src x (fun j => .atom (v j))) (dst : Fast src x (fun j => .atom (w j))) :
    Fast src x (fun j => row legData (Test.optimized (q j) (G j) (v j) (w j))) :=
  h.journey (h.bestRoute start dst) (fun _ => (Test.best_spec _ _ _ _).1.valid) start dst

theorem Fast.backward (list : Fast src x (fun j => row legData (as j))) (s : Space src x) :
    Fast src x (fun j => row legData (Test.backward (as j))) := by
  have arg := Fast.id (fun m : Slots as => src m.1) (fun m => .pair (x m.1) (legData (item as m)))
  have map := list.map (list.len s) legData (fun _ => Test.Leg.flip)
    ((arg.snd.fst.snd.pair arg.snd.fst.fst).pair arg.snd.snd)
  exact map.reverse (map.len s)

theorem ScaleRun.recipe (h : ScaleRun src x G q M) (data : Fast src x (fun j => edge (e j))) :
    Fast src x (fun j => row legData (Test.recipe (q j) (G j) (e j))) := by
  have plain : Fast src x (fun j => legData (Test.plain (e j))) :=
    (data.fst.pair data.snd.fst).pair ((Fast.nil _ _ Data.atom).pair data.one)
  have before := Decides.memEdge data (h.data.oriented h.size.edges) h.space
  have dir := Decides.edgeEq data (h.link data.fst data.snd.fst) h.space
  exact before.select (row legData) plain.one (dir.select (row legData)
    (h.optimized data.fst data.snd.fst) ((h.optimized data.snd.fst data.fst).backward h.space))

end KMST.RAM
