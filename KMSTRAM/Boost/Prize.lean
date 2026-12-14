import KMSTRAM.Boost.Minimize
import KMSTRAM.PrizeSource

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

open PrizeFlow

abbrev premium := Boost.Priced.propose oracleTest

theorem PremiumJob.prize (h : PremiumJob src x i) (r : Rat) :
    Fast src x (fun j => tree (premium (i j) r)) ∧
    ∀ j, Builds (i j).G (premium (i j) r).vertices (premium (i j) r).edges := by
  letI : PrizeScale := Boost.Priced.factorAt r
  obtain ⟨N,source⟩ := h.source
  have run := source.execute h.toProblem
  refine ⟨h.output (pop := fun j => (PrizeFlow.execute (i j) policy).1.data)
    run.snd (fun j => (execution_record (source.oracle j)).valid),?_⟩
  intro j
  have oracle := source.oracle j
  obtain ⟨valid,done,_⟩ := execute_spec oracle.conn (strategy oracleTest)
  exact ((execution_record oracle).pruned done (ready_end oracle).ok.chain
    valid.budget (settled_end oracle) (charges_end oracle)).1

end KMST.RAM
