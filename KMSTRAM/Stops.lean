import KMSTRAM.ChainRun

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

def arrival (bs : Test.Chain) (y : Nat) := (bs.map Test.Block.src).headD y
def stops (y : Nat) : Test.Chain → List (Test.Block × Nat)
  | [] => []
  | a::tail => (a,arrival tail y) :: stops y tail

def stopData (a : Test.Block × Nat) := (blockData a.1).pair (.atom a.2)
def stopCost (q : Test.Scale) (G : Graph) (a : Test.Block × Nat) :=
  a.1.price q G + Metric.distance G a.1.dst a.2

theorem stop_mem {bs : Test.Chain} {y : Nat} {a : Test.Block × Nat} (h : a ∈ stops y bs) :
    a.1 ∈ bs := by
  induction bs with
  | nil => simp [stops] at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with eq|mem
    · rw [eq];exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih mem)

theorem stops_length (y : Nat) (bs : Test.Chain) : (stops y bs).length = bs.length := by
  induction bs <;> simp_all [stops]

theorem fare_eq (q : Test.Scale) (G : Graph) (x y : Nat) (bs : Test.Chain) :
    Test.fare q G y bs x =
      Metric.distance G x (arrival bs y) + total (stopCost q G) (stops y bs) := by
  induction bs generalizing x with
  | nil => simp [Test.fare,arrival,total,stops,Rat.add_zero]
  | cons a bs ih =>
    rw [Test.fare,ih]
    change _ = Metric.distance G x a.src +
      ((a.price q G + Metric.distance G a.dst (arrival bs y)) + total (stopCost q G) (stops y bs))
    rw [Rat.add_assoc,Rat.add_assoc]

theorem Fast.arrival (list : Fast src x (fun j => chainData (bs j)))
    (cap : Bound src (fun j => (bs j).length)) (dst : Fast src x (fun j => .atom (w j))) :
    Fast src x (fun j => .atom (RAM.arrival (bs j) (w j))) := by
  have map := list.map cap Data.atom (fun _ => Test.Block.src) (by exact (Fast.id _ _).snd.fst)
  exact (map.getD (Fast.const _ _ 0) (cap.mono (by simp)) dst).congr
    (by intro j;rw [RAM.arrival,List.headD_eq_getD])

theorem Fast.stops (list : Fast src x (fun j => chainData (bs j))) (s : Space src x)
    (dst : Fast src x (fun j => .atom (w j))) :
    Fast src x (fun j => row stopData (RAM.stops (w j) (bs j))) := by
  let ix (m : Slots bs) := m.1
  let tail (m : Slots bs) := RAM.stops (w m.1) (after bs m)
  have arg := Fast.id (fun m : Slots bs => src m.1)
    (fun m => .pair (x m.1) (.pair (chainData (item bs m :: after bs m)) (row stopData (tail m))))
  have len : Bound (fun m : Slots bs => src m.1) (fun m => (after bs m).length) :=
    ((list.len s).pull ix).mono (by intro m;simp [after,ix])
  have st := arg.snd.fst.uncons.snd.arrival len (arg.fst.comp (dst.pull ix))
  refine list.suffix (list.len s) (fun j cs => row stopData (RAM.stops (w j) cs))
    (Fast.nil _ _ stopData) ?_
  exact Fast.cons (a := fun m => (item bs m,RAM.arrival (after bs m) (w m.1)))
    (arg.snd.fst.uncons.fst.pair st) arg.snd.snd (len.mono (by simp [stops_length]))

theorem ScaleRun.fare (h : ScaleRun src x G q M)
    (list : Fast src x (fun j => chainData (bs j))) (sub : ∀ j, bs j ⊆ Test.blocks (q j) (G j))
    (start : Fast src x (fun j => .atom (v j))) (dst : Fast src x (fun j => .atom (w j))) :
    Fraction src x (fun j => Test.fare (q j) (G j) (w j) (bs j) (v j)) := by
  have front := h.data.distance h.size start (list.arrival (list.len h.space) dst)
  have rest := list.stops h.space dst
  let xs j := stops (w j) (bs j)
  have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (stopData (item xs m)))
  have a := h.each rest
  have price := a.blockPrice arg.snd.fst (fun m => sub m.1 (stop_mem (item_mem xs m)))
  have dist := a.data.distance a.size arg.snd.fst.snd.fst arg.snd.snd
  have val := rest.total h.space (fun j => stopCost (q j) (G j)) (price.add dist).run
  exact (front.add val).congr (fun _ => (fare_eq _ _ _ _ _).symm)

end KMST.RAM
