import KMSTRAM.IntegerCosts.Wire
import KMST.IntegerCosts.Grid

/-! Machine construction of the integer guesses. Each state stays below
the sentinel Ms²+1 and each iteration uses bounded natural arithmetic. -/
namespace KMST.RAM.Short.GridDriver
open Driver IntegerCosts
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [knobs : Tuning]

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {s n : ι → Nat}

theorem valueRun (a : Counter src x s) (idx : Counter src x n) :
    Fast src x (fun i => .atom (value (s i) (n i))) := by
  have lo := (Counter.const src x M).mul a
  have hi := (lo.mul a).add (.const _ _ 1)
  refine idx.run.iterate idx.bound Data.atom (fun i => value (s i)) lo.run ?_
  let ix (j : Steps n) := j.1
  let b (j : Steps n) := value (s j.1) j.2.val
  let env (j : Steps n) := Data.pair (x j.1) (.atom (b j))
  have arg := Fast.id (fun j : Steps n => src j.1) env
  have limitRun := (hi.pull ix).comp arg.fst
  have prev : Counter (fun j : Steps n => src j.1) env b :=
    ⟨arg.snd,limitRun.bound.mono (fun j => bounded _ _)⟩
  have quo : Counter (fun j : Steps n => src j.1) env (fun j => b j / resolution) :=
    ⟨prev.run.bin (Fast.const _ _ resolution) .div
      (prev.bound.mono (fun _ => Nat.div_le_self _ _)),
      prev.bound.mono (fun _ => Nat.div_le_self _ _)⟩
  have raw := (prev.add quo).add (.const _ _ 1)
  refine ((Decides.le raw.run limitRun.run).branch raw.run limitRun.run).congr ?_
  intro j
  change (if b j + b j/resolution + 1 ≤ upper (s j.1)+1 then
    Data.atom (b j + b j/resolution + 1) else Data.atom (upper (s j.1)+1)) =
      Data.atom (tick (s j.1) (b j))
  rw [tick,Nat.min_def]
  split <;> rfl

theorem gridRun (a : Counter src x s) (storage : Space src x) :
    Fast src x (fun i => row fraction (guesses (s i))) := by
  have lo := (Counter.const src x M).mul a
  have hi := lo.mul a
  have steps := (Counter.const src x resolution).mul
    ((a.mul (.const _ _ 2)).binaryCount.sub (.const _ _ 1))
  let is i := List.range (fuel (s i))
  let ns i := (is i).map (value (s i))
  let ok i := (ns i).filter fun b => decide (b ≤ upper (s i))
  have indices : Fast src x (fun i => row Data.atom (is i)) := steps.run.range steps.bound
  have vals : Fast src x (fun i => row Data.atom (ns i)) := by
    refine indices.map (indices.len storage) Data.atom (fun i => value (s i)) ?_
    let ix (j : Slots is) := j.1
    have arg := Fast.id (fun j : Slots is => src j.1)
      (fun j => .pair (x j.1) (.atom (item is j)))
    exact valueRun ((a.pull ix).comp arg.fst)
      ⟨arg.snd,(steps.bound.pull ix).mono (fun j => Nat.le_of_lt (List.mem_range.mp (item_mem is j)))⟩
  have keep : Fast src x (fun i => row Data.atom (ok i)) := by
    refine vals.filter (vals.len storage) (fun i b => decide (b ≤ upper (s i))) ?_
    let ix (j : Slots ns) := j.1
    have arg := Fast.id (fun j : Slots ns => src j.1)
      (fun j => .pair (x j.1) (.atom (item ns j)))
    exact (Decides.le arg.snd (arg.fst.comp (hi.run.pull ix))).congr
      (fun _ => (decide_eq_true_iff).symm)
  refine keep.map (keep.len storage) fraction (fun _ b => (b : Rat)) ?_
  let ix (j : Slots ok) := j.1
  have arg := Fast.id (fun j : Slots ok => src j.1)
    (fun j => .pair (x j.1) (.atom (item ok j)))
  exact (arg.snd.cast ((hi.bound.pull ix).mono (fun j =>
    of_decide_eq_true (List.mem_filter.mp (item_mem ok j)).2))).run

end KMST.RAM.Short.GridDriver
