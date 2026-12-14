import KMST.Test.Pair
import KMST.PrizeFlow.Solve

set_option linter.unusedSectionVars false
section
variable [knobs : KMST.Tuning]

/-! Bounded terminal search, bounded-memory discount paths and shifted
geometric intervals instantiate the metric test of the one-purchase driver. -/
namespace KMST.Test
open Growth PrizeFlow

def shifts (i : Input) (old h : Labels) :=
  (List.range period).findSome? fun t =>
    sweep i.root h old (grid (precision i.G) period t) i.G i.G

def metricTest : PrizeFlow.Test := fun i old h =>
  match rootScan i h with
  | some v => some (rootConnection i v)
  | none => shifts i old h

def Rejected (i : Input) (h : Labels) :=
  rootScan i h = none ∧
    ∀ t < period, Clear i.root h (grid (precision i.G) period t) i.G

variable {i : Input} {old h : Labels} {c : Connection}

theorem rejected (no : metricTest i old h = none) : Rejected i h := by
  unfold metricTest at no
  cases result : rootScan i h with
  | some v => rw [result] at no;contradiction
  | none =>
    rw [result] at no
    exact ⟨result,fun _ ht => clear_iff.mp (List.findSome?_eq_none_iff.mp no _ (List.mem_range.mpr ht))⟩

theorem prior_rejected (conn : Connected i.G) (prior : Prior metricTest i old) :
    Rejected i old := by
  rcases prior with rfl|⟨_,no⟩
  · exact ⟨rootScan_zero _,fun t _ => Clear.zero _ _ (grid_valid _ _ period_ge) conn⟩
  · exact rejected no

theorem Rejected.negative (conn : Connected i.G) (complete : Purchase.Complete i.G)
    (lab : Labeling i h) (no : Rejected i h) : Negative i h := by
  intro O tree root
  by_cases pos : 0 < O.cost
  · have sub : O.vertices ⊆ i.vertices := fun _ hu => List.mem_range.mpr (tree.valid _ hu)
    apply full_bound tree pos
    apply shifted_bound (fun _ hv => lab.2 _ (sub hv))
      (fun _ hv => rootScan_upper conn complete no.1 (sub hv))
    intro t ht
    exact Clear.select (grid_valid _ _ period_ge) (grid_spaced _ _ period_ge)
      (no.2 t ht) conn lab.1 tree root
  rw [rootScan_cost conn no.1 lab tree root pos,Rat.mul_zero]
  exact O.nonneg

theorem metric_positive (conn : Connected i.G)
    (oz : old i.root = 0) (hz : h i.root = 0) (prior : Rejected i old)
    (yes : metricTest i old h = some c) : Positive i old h c := by
  unfold metricTest at yes
  cases result : rootScan i h with
  | some v =>
    rw [result] at yes
    cases yes
    exact rootScan_positive conn hz prior.1 result
  | none =>
    rw [result] at yes
    obtain ⟨t,ht,found⟩ := List.exists_of_findSome?_eq_some
      (show shifts i old h = some c from yes)
    have valid := grid_valid (precision i.G) t period_ge
    have good := sweep_success valid (ordered valid (grid_spaced _ _ period_ge))
      conn conn rfl i.validRoot hz oz (prior.2 t (List.mem_range.mp ht)) found
    exact good.positive conn valid hz oz

theorem metric_tests : Tests metricTest := by
  intro i conn complete old h before lab prior
  cases result : metricTest i old h with
  | some c => exact metric_positive conn before.1 lab.1 (prior_rejected conn prior) result
  | none => exact Rejected.negative conn complete lab (rejected result)

def solve := algorithm metricTest

theorem approximation {G : Graph} {k : Nat}
    (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    Approx G k (solve G k) :=
  PrizeFlow.approximation metric_tests conn pos cap

end KMST.Test
end

namespace KMST.Test
local instance : Tuning := numerical

theorem solve_194281 {G : Graph} {k : Nat}
    (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    let t := solve G k
    Builds G t.vertices t.edges ∧ t.vertices.length = k ∧
      ∀ u : Tree, Builds G u.vertices u.edges → u.vertices.length = k →
        100000 * t.cost ≤ 194281 * u.cost := by
  intro t
  obtain ⟨feasible,ratio⟩ := approximation conn pos cap
  refine ⟨feasible.tree,feasible.quota,?_⟩
  intro u built size
  have le : t.cost ≤ target * u.cost := ratio u ⟨built,size⟩
  have eq : 100000 * target = 194281 := by decide +kernel
  have price := Rat.mul_le_mul_of_nonneg_left le (by decide +kernel : (0:Rat) ≤ 100000)
  rw [← Rat.mul_assoc,eq] at price
  exact price

end KMST.Test
