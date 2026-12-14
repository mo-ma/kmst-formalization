import KMSTRAM.Power
import KMSTRAM.Tuples

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Driver
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {a b : ι → Nat}

theorem Fast.mul (h : Fast src x (fun i => .atom (a i)))
    (k : Fast src x (fun i => .atom (b i))) (ca : Bound src a) (cb : Bound src b) :
    Fast src x (fun i => .atom (a i * b i)) := h.bin k .mul (ca.mul cb)

theorem Fast.grid (h : Fast src x (fun i => .atom (a i))) (cap : Bound src a)
    (p : Parameters) (m : Nat) :
    Fast src x (fun i => row fraction (Grid.grid p m (a i))) := by
  let n (i : ι) := m*a i
  let L (i : ι) := 3*n i+1
  let idx (i : ι) := List.range (L i)
  have size : Bound src n := (Bound.const _ m).mul cap
  have length : Bound src L :=
    ((Bound.const _ 3).mul size).add (Bound.const _ 1)
  have count : Fast src x (fun i => .atom (n i)) :=
    (Fast.const _ _ m).mul h (Bound.const _ m) cap
  have full : Fast src x (fun i => .atom (L i)) :=
    ((Fast.const _ _ 3).mul count (Bound.const _ 3) size).succ ((Bound.const _ 3).mul size)
  let r := 1+p.eta
  have start := (Fraction.const src x 1).div ((Fraction.const src x r).pow count size)
  have len : Bound src (fun i => (idx i).length) := length.mono (by simp [idx])
  refine (full.range length).map len fraction (fun i t => (1 / r^(n i)) * r^t) ?_
  let ix (j : Slots idx) := j.1
  let env (j : Slots idx) := Data.pair (x j.1) (.atom (item idx j))
  have arg := Fast.id (fun j : Slots idx => src j.1) env
  have top : Bound (fun j : Slots idx => src j.1) (item idx) :=
    (length.pull ix).mono (fun j => Nat.le_of_lt (List.mem_range.mp (item_mem idx j)))
  have mult := (Fraction.const _ _ r).pow arg.snd top
  exact (((start.pull ix).comp arg.fst).mul mult).run

namespace Instance

def keyList (i : Instance) := keys i.G.n (bits i.input) limit

theorem key_generator : Fast input data (fun i => row (encodeKey fraction) i.keyList) :=
  keys_of_grid fraction (original.size.grid (Bound.input _) _ _)

theorem key_count : Bound input (fun i => i.keyList.length) := by
  refine ((((Bound.const _ (3*resolution)).mul (Bound.input input)).add (Bound.const _ 1)).mul
    ((nBound.add (Bound.const _ 1)).pow limit)).mono ?_
  intro i
  rw [keyList,Driver.count]
  exact Nat.le_refl _

end Instance
end KMST.RAM
