import KMSTRAM.GridCount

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

theorem Counter.level (num : Counter src x n) (period : Nat) (index : Counter src x k) :
    Fraction src x (fun j => Test.level (n j) period (k j)) := by
  have base := Fraction.const src x Test.base
  have mag := base.pow num.run num.bound
  have lower := ((base.mul mag).mul mag).inv
  have factor := (base.pow (Fast.const _ _ period) (Bound.const _ period)).inv
  exact (lower.mul factor).mul (base.pow index.run index.bound)

theorem Counter.interval (num : Counter src x n) (period : Nat) (index : Counter src x k) :
    Fast src x (fun j => gridCell (Test.interval (n j) period (k j))) :=
  (num.level period index).run.pair
    ((num.level period (index.add (.const _ _ (period-1)))).run.pair (Fast.const _ _ (Test.gridCap period)))

theorem Counter.grid (num : Counter src x n) (period : Nat) (pos : 0 < period)
    (shift : Counter src x k) (s : Space src x) :
    Fast src x (fun j => row gridCell (Test.grid (n j) period (k j))) := by
  have top : Counter src x (fun j => Test.topIndex (n j) period) :=
    (Counter.const _ _ period).add ((((Counter.const _ _ 1).add num).add num).add num)
  let len j := Test.topIndex (n j) period / period + 1
  have cnt : Counter src x len := (top.quotient s period pos).add (.const _ _ 1)
  let xs j := List.range (len j)
  let ix (m : Slots xs) := m.1
  let env (m : Slots xs) := Data.pair (x m.1) (.atom (item xs m))
  have arg := Fast.id (fun m : Slots xs => src m.1) env
  have idx : Counter (fun m : Slots xs => src m.1) env (item xs) :=
    ⟨arg.snd,(cnt.bound.pull ix).mono (fun m => Nat.le_of_lt (List.mem_range.mp (item_mem xs m)))⟩
  have c := ((shift.pull ix).comp arg.fst).add ((Counter.const _ _ period).mul idx)
  have list := cnt.run.range cnt.bound
  exact list.map (list.len s) gridCell (fun j a => Test.interval (n j) period (k j + period*a))
    (((num.pull ix).comp arg.fst).interval period c)

theorem Fast.findSome {α β : Type} {e : α → Data} {xs : ι → List α}
    (list : Fast src x (fun j => row e (xs j))) (s : Space src x) (d : β → Data)
    (fn : ι → α → Option β)
    (step : Fast (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (e (item xs m)))
      (fun m => optional d (fn m.1 (item xs m)))) :
    Fast src x (fun j => optional d ((xs j).findSome? (fn j))) :=
  ((list.filterMap (list.len s) d fn step).firstOpt s).congr (by simp [List.head?_filterMap])

end KMST.RAM
