import KMSTRAM.FirstQuery

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {B : ι → Rat} {r : ι → Search.Result}

open First

def outcome : Outcome → Data
  | .direct a => .pair (.atom 0) (tree a)
  | .buy z l => .pair (.atom 1) (.pair (fraction z) (fraction l))
  | .transition z l b => .pair (.atom 2) (.pair (fraction z) (.pair (fraction l) (fraction b)))

def finishSearch (a : Input) (b : Rat) (d : Nat) (q : Search.Result) :=
  let z := (First.resolve a b d q).1
  if d ≤ First.size (point a (priceLine b) q.hi) then
    Outcome.transition z q.lo q.hi
  else Outcome.buy z q.lo

theorem Problem.finishSearch (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (a : Fraction src x B) (quota : Counter src x k) (b : Fast src x (fun j => bracket (r j))) :
    Fast src x (fun j => outcome (RAM.finishSearch (i j) (B j) (k j) (r j))) := by
  have z := h.resolve a quota b
  have pt := h.point a.priceLine (b.snd.price h.space)
  have good := Decides.le quota.run (pt.pruned valid).fst.length
  have left := (Fast.const _ _ 2).pair (z.run.pair b)
  have right := (Fast.const _ _ 1).pair (z.run.pair b.fst)
  refine (good.branch left right).congr ?_
  intro j
  dsimp only [RAM.finishSearch,First.size]
  split <;> rfl

theorem search_eq (a : Input) (b : Rat) (d : Nat) :
    First.search a b d =
      if threshold explicit b ≤ First.value (atPrice a 0) d then .buy 0 0
      else if d ≤ First.size (atPrice a 0) then .direct (orderTree (pruned (atPrice a 0)) (atPrice a 0).root)
      else finishSearch a b d (firstBracket a b d) := by
  by_cases high : threshold explicit b ≤ First.value (atPrice a 0) d
  · simp only [First.search,First.first,if_pos high]
  by_cases enough : d ≤ First.size (atPrice a 0)
  · simp only [First.search,First.first,if_neg high,if_pos enough]
  simp only [First.search,First.first,if_neg high,if_neg enough]
  rfl

theorem Problem.search (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (a : Fraction src x B) (quota : Counter src x k) :
    Fast src x (fun j => outcome (First.search (i j) (B j) (k j))) := by
  have start := h.atPrice (.const _ _ 0)
  have early := Decides.priceLE a.threshold (start.value quota)
  have done := start.pruned (fun j => by rw [First.fixed_eq,Input.vertices,First.graph_eq];exact valid j)
  have enough := Decides.le quota.run done.fst.length
  have treeRun := done.orderTree start.data.snd.fst h.space
  have cut := h.firstBracket valid a quota
  have rest := h.finishSearch valid a quota cut
  have fast := enough.branch ((Fast.const _ _ 0).pair treeRun) rest
  refine (early.branch (Fast.fixed _ _ (outcome (.buy 0 0))) fast).congr ?_
  intro j
  rw [search_eq]
  dsimp only [First.size]
  split
  · rfl
  · split <;> rfl

end KMST.RAM
