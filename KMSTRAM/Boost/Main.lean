import KMSTRAM.Boost.Driver

namespace KMST.RAM
open WordRAM Bit
set_option autoImplicit false
local instance : Tuning := numerical

variable {repair : Boost.Repair}

theorem Predictor.guarantee (solver : Predictor repair) {G : Graph} {k : Nat}
    (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    let t := Boost.algorithm repair G k
    Feasible G k t ∧ ∀ u, Feasible G k u → t.cost ≤ (193135/100000)*u.cost := by
  obtain ⟨tree,quota,cmp⟩ := Boost.approximation_193135 solver.correct.bound conn pos cap
  refine ⟨⟨tree,quota⟩,?_⟩
  intro u good
  have e := cmp u good.tree good.quota
  apply Rat.le_of_mul_le_mul_left _ (by decide : (0:Rat) < 100000)
  rw [← Rat.mul_assoc,show (100000:Rat)*(193135/100000) = 193135 by decide +kernel]
  exact e

end KMST.RAM
