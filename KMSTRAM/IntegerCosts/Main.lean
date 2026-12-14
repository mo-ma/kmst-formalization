import KMSTRAM.IntegerCosts.DriverRun
import KMSTRAM.IntegerCosts.Rebase
import KMST.Accuracy

/-! Sections 7 and 8. The outer input and output use the original rationals.
All constants, including the grid scale, are fixed before receiving the graph. -/
namespace KMST.RAM.Short
open IntegerCosts Preprocess
set_option autoImplicit false

section
variable [knobs : Tuning]

theorem reductionAlgorithm {oracle : Second.PrizeSolver}
    (correct : PrizeFlow.Satisfies oracle) (fast : GridDriver.PrizeRun oracle) :
    Fast wire datum (fun i => tree (IntegerCosts.reduce oracle i.G i.k)) := by
  have free := Decides.priceEq tauFast (Fraction.const wire datum 0)
  have back := restoreFast (rebase (GridDriver.coreFast oracle correct fast))
  refine (free.branch anchorFast back).congr ?_
  intro i
  simp only [IntegerCosts.reduce]
  split <;> rfl

/-- The conditional one-purchase theorem for the fixed parameters in
Tuning. The prize oracle is used only on the reached purchase requests. -/
theorem reduction {oracle : Second.PrizeSolver}
    (correct : PrizeFlow.Satisfies oracle) (fast : GridDriver.PrizeRun oracle) :
    Claim (IntegerCosts.reduce oracle) explicit.ratio := by
  obtain ⟨p,K,e,det,go⟩ := compile (solve := IntegerCosts.reduce oracle)
    (reductionAlgorithm correct fast)
  refine ⟨p,K,e,det,?_⟩
  intro G k c pos cap
  exact ⟨go ⟨G,k,c,pos,cap⟩,IntegerCosts.approximation oracle correct c pos cap⟩

theorem integerAlgorithm :
    Fast wire datum (fun i => tree (IntegerCosts.solve i.G i.k)) :=
  reductionAlgorithm PrizeFlow.actual_satisfies GridDriver.prizeRun

/-- The approximation factor includes the rounding loss. -/
theorem one_purchase : Claim IntegerCosts.solve explicit.ratio :=
  reduction PrizeFlow.actual_satisfies GridDriver.prizeRun

theorem one_purchase_target : Claim IntegerCosts.solve target := by
  obtain ⟨p,K,e,det,go⟩ := one_purchase
  refine ⟨p,K,e,det,?_⟩
  intro G k c pos cap
  obtain ⟨run,tree,cost⟩ := go G k c pos cap
  exact ⟨run,tree,fun u hu => Rat.le_trans (cost u hu)
    (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt ratio_lt_target) u.nonneg)⟩

end

/-- Theorem 1, rational upper bounds strictly above 1 + 2√2/3. -/
theorem main_ratio {R : Rat} (above : Accuracy.Above R) :
    ∃ cfg : Tuning, Claim (@IntegerCosts.solve cfg) R := by
  obtain ⟨cfg,exactGoal⟩ := Accuracy.choose above
  exact ⟨cfg,exactGoal ▸ @one_purchase_target cfg⟩

/-- Theorem 1, the fixed accuracy family. A real number is a lower Dedekind cut. -/
theorem main_delta (δ : Accuracy.Cut) (positive : δ.below 0) :
    ∃ (R : Rat) (cfg : Tuning), Accuracy.Above R ∧
      (Accuracy.limitingFactor + δ).below R ∧ Claim (@IntegerCosts.solve cfg) R := by
  obtain ⟨R,above,below⟩ := Accuracy.between δ positive
  obtain ⟨cfg,cert⟩ := main_ratio above
  exact ⟨R,cfg,above,below,cert⟩

local instance explicitTuning : Tuning := numerical

/-- Theorem 1 with the choices in Section 8.2 and M = 2^24. -/
theorem main194281 : Claim IntegerCosts.solve (194281/100000) := one_purchase_target

theorem standard194281 : Standard IntegerCosts.solve := standard integerAlgorithm

end KMST.RAM.Short
