import KMSTRAM.GraphRun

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

theorem GraphRun.candidates (h : GraphRun src x G) (root : Fast src x (fun j => .atom (r j)))
    (terms : Fast src x (fun j => row Data.atom (us j))) (cap : ∀ j, (us j).length ≤ M) :
    Fast src x (fun j => row tree (Test.candidates (G j) (r j) (us j))) := by
  let choices j := Test.pathChoices (G j) (us j).length
  let trees j := (choices j).map (fun ps => Test.connect (r j) ps.flatten)
  have size : Counter src x (fun j => (us j).length) := ⟨terms.length,terms.len h.space⟩
  have options : Fast src x (fun j => row (row pathData) (choices j)) :=
    h.paths.enumerate (h.paths.len h.space) ((Counter.const _ _ 2).mul size)
      (M := 2*M) (fun j => Nat.mul_le_mul_left 2 (cap j))
  have arg := Fast.id (fun m : Slots choices => src m.1)
    (fun m => .pair (x m.1) (row pathData (item choices m)))
  have s := options.slots h.space
  have all : Fast src x (fun j => row tree (trees j)) :=
    options.map (options.len h.space) tree (fun j ps => Test.connect (r j) ps.flatten)
      ((arg.snd.flatten s).connect s (arg.fst.comp (root.pull (fun m : Slots choices => m.1))))
  have val := Fast.id (fun m : Slots trees => src m.1)
    (fun m => .pair (x m.1) (tree (item trees m)))
  refine all.dfilter h.space (fun j t => decide (us j ⊆ t.vertices)) ?_
  exact (Decides.subset (val.fst.comp (terms.pull (fun m : Slots trees => m.1))) val.snd.fst
    (all.slots h.space)).congr (by simp)

theorem GraphRun.steiner (h : GraphRun src x G) (root : Fast src x (fun j => .atom (r j)))
    (terms : Fast src x (fun j => row Data.atom (us j))) (cap : ∀ j, (us j).length ≤ M) :
    Fast src x (fun j => tree (Test.steiner (G j) (r j) (us j))) := by
  have all := h.candidates root terms cap
  have best := all.least h.space (fun _ => Tree.cost) (by
    exact ((Fast.id _ _).snd.treeCost (all.slots h.space)).run)
  have single := root.cons (Fast.nil _ _ Data.atom) (Bound.const _ 0)
  exact best.defaultVal (a := fun j => (⟨[r j],[]⟩ : Tree)) (single.pair (Fast.nil _ _ edge))

end KMST.RAM
