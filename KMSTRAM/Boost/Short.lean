import KMSTRAM.Steiner.Search
import KMSTRAM.CostGrid
import KMSTRAM.IntegerCosts.RoundRun

/-! Appendix B uses the original rational costs. The estimates start at
the bottleneck and stop when the multiplier exceeds k - 1. -/
namespace KMST.RAM.Short
open WordRAM Driver Preprocess
open Instance (premiumPlan reconstruct_eq)
set_option autoImplicit false
local instance : Tuning := numerical

namespace GridDriver

theorem powersRun : Fast wire datum (fun i => row fraction (Boost.powers i.k)) := by
  have quotaC : Counter wire datum Instance.k := ⟨quota,nBound.mono Instance.cap⟩
  have digits := (quotaC.mul (.const _ _ 2)).binaryCount.sub (.const _ _ 1)
  have steps := ((Counter.const wire datum resolution).mul digits).add (.const _ _ 1)
  let idx (i : Instance) := List.range (IntegerCosts.fuel i.k+1)
  have list : Fast wire datum (fun i => row Data.atom (idx i)) := steps.run.range steps.bound
  refine list.map (list.len inputSpace) fraction (fun _ j => (1+explicit.eta)^j) ?_
  let ix (j : Slots idx) := j.1
  have arg := Fast.id (fun j : Slots idx => wire j.1)
    (fun j => .pair (datum j.1) (.atom (item idx j)))
  have top : Bound (fun j : Slots idx => wire j.1) (item idx) :=
    (steps.bound.pull ix).mono (fun j => Nat.le_of_lt (List.mem_range.mp (item_mem idx j)))
  exact ((Fraction.const _ _ (1+explicit.eta)).pow arg.snd top).run

theorem pricesRun : Fast wire datum (fun i => row fraction (Boost.prices i.G i.k)) := by
  let xs (i : Instance) := Boost.powers i.k
  let good (i : Instance) := (xs i).filter fun z => decide (z ≤ ((i.k-1:Nat):Rat))
  have kept : Fast wire datum (fun i => row fraction (good i)) := by
    refine powersRun.filter (powersRun.len inputSpace) (fun i z => decide (z ≤ ((i.k-1:Nat):Rat))) ?_
    let ix (j : Slots xs) := j.1
    have arg := Fast.id (fun j : Slots xs => wire j.1)
      (fun j => .pair (datum j.1) (fraction (item xs j)))
    have val := arg.snd.price (powersRun.slots inputSpace)
    have cap := ((sizeFast.run.cast sizeFast.bound).pull ix).comp arg.fst
    exact (Decides.priceLE val cap).congr (fun _ => decide_eq_true_iff.symm)
  refine kept.map (kept.len inputSpace) fraction (fun i z => IntegerCosts.tau i.G i.k * z) ?_
  let ix (j : Slots good) := j.1
  have arg := Fast.id (fun j : Slots good => wire j.1)
    (fun j => .pair (datum j.1) (fraction (item good j)))
  exact (((tauFast.pull ix).comp arg.fst).mul (arg.snd.price (kept.slots inputSpace))).run

local instance rationalGrid : CostGrid where
  values i := Boost.prices i.G i.k
  nonnegative _ _ h := Boost.nonnegative h
  compute := pricesRun

variable {repair : Boost.Repair}
theorem premiumJob : PremiumJob raw env base :=
  ⟨prepared,fixed_valid,
    fun j => Metric.closure_connected (R := region j.val) j.val.1.G
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (base j).validRoot),
    fun j => Second.complete j.val.1.G (region j.val)⟩

theorem premiumHandler (solver : Predictor repair) : Handles (premiumPlan repair) := by
  refine active_fast.casesOn ?_ ?_
  · have run := premiumJob.candidate solver quota_run price_fast
    refine run.some.congr ?_
    intro m
    unfold attempt premiumPlan
    dsimp only
    split
    · rfl
    · rename_i bad; exact False.elim (bad m.property)
  · refine (Fast.fixed _ _ (optional tree none)).congr ?_
    intro m
    unfold attempt premiumPlan
    dsimp only
    split
    · rename_i good; exact False.elim (m.property good)
    · rfl

theorem premiumAlgorithm (solver : Predictor repair) :
    Fast wire datum (fun i => tree (Boost.algorithm repair i.G i.k)) := by
  refine (outer _ (reconstruct _ (premiumHandler solver))).congr ?_
  intro i
  unfold Plan.answer Plan.candidates
  have eq := funext (reconstruct_eq repair i)
  rw [eq]
  rfl

end GridDriver

theorem main193135 : Claim Steiner.solve (193135/100000) := by
  have solver := steinerPredictor Steiner.solver_spec steinerFast
  obtain ⟨p,K,e,det,go⟩ := compile (solve := Steiner.solve) (GridDriver.premiumAlgorithm solver)
  refine ⟨p,K,e,det,?_⟩
  intro G k c pos cap
  exact ⟨go ⟨G,k,c,pos,cap⟩, solver.guarantee c pos cap⟩

theorem standard193135 : Standard Steiner.solve :=
  standard (GridDriver.premiumAlgorithm (steinerPredictor Steiner.solver_spec steinerFast))

end KMST.RAM.Short
