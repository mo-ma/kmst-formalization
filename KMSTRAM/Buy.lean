import KMSTRAM.Change

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {u : ι → Input} {B z q : ι → Rat} {b : ι → Bool} {r : ι → Search.Result}
  {a : ι → Tree} {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel}

open Second Purchase

def prizeTree := PrizeFlow.solve Test.metricTest

theorem prize_builds {a : Input} (conn : Connected a.G) (full : Purchase.Complete a.G) :
    Builds a.G (prizeTree a).vertices (prizeTree a).edges := by
  have oracle : PrizeFlow.Oracle Test.metricTest a := ⟨Test.metric_tests,conn,full⟩
  obtain ⟨valid,done,_⟩ := PrizeFlow.execute_spec oracle.conn (PrizeFlow.strategy Test.metricTest)
  exact ((PrizeFlow.execution_record oracle).pruned done
    (PrizeFlow.ready_end oracle).ok.chain valid.budget (PrizeFlow.settled_end oracle)
    (PrizeFlow.charges_end oracle)).1

theorem Problem.buy {oracle : PrizeSolver} (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (conn : ∀ j, Connected (i j).G) (full : ∀ j, Purchase.Complete (i j).G)
    (quota : Counter src x k) (value : Fraction src x B) (price : Fraction src x z)
    (sample : Fraction src x t)
    (okTree : ∀ a : Input, Connected a.G → Purchase.Complete a.G →
      Builds a.G (oracle a).vertices (oracle a).edges)
    (run : Fast src x (fun j => tree (oracle (Param.point (i j) (First.priceLine (B j)) (z j))))) :
    Fast src x (fun j => tree (Second.buy Moving.solve oracle (i j) (B j) (k j) (z j) (t j))) := by
  let base j := Param.point (i j) (First.priceLine (B j)) (z j)
  have u := h.point value.priceLine price
  have ok (j : ι) := okTree (base j) (conn j) (full j)
  have ps := u.pieces value run ok
  have bought := u.enabled ps
  have treeRun := bought.pruned valid
  have short := Decides.lt treeRun.fst.length quota.run
  have zero := Decides.priceEq price (.const _ _ 0)
  have small := Decides.lt (u.size valid).run quota.run
  have next := u.second valid quota value run ok
  have immediate := u.restore ps treeRun quota
  have crossing := u.change valid quota value run ok
  have prior := h.point value.priceLine sample
  have trans := u.transition prior u (fun _ => rfl) (fun _ => rfl) valid quota
  have last := trans.orderTree h.data.snd.fst h.space
  refine (short.branch next (zero.branch immediate (small.branch crossing last))).congr ?_
  intro j
  dsimp only [Second.buy,First.size,Second.boughtGraph]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

end KMST.RAM
