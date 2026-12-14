import KMST.Test.Solve

/-! Section 6, specialized to the prize vectors used by the reduction.
The output tree is fixed before quantifying over rooted competitors. -/
namespace KMST.PrizeFlow
open Growth
set_option autoImplicit false
variable [knobs : Tuning]

theorem rooted_comparison [prices : PrizeScale] (i : Input) (conn : Connected i.G) (full : Purchase.Complete i.G) :
    let H := output i (execute i (strategy Test.metricTest)).1.data
    Builds i.G H.vertices H.edges ∧ i.root ∈ H.vertices ∧
    ∀ O : Tree, Builds i.G O.vertices O.edges → i.root ∈ O.vertices →
      H.cost ≤ 2 * (total (prize i) H.vertices - total (prize i) O.vertices +
        (1-explicit.kappa)*O.cost) := by
  intro H
  have oracle : Oracle Test.metricTest i := ⟨Test.metric_tests,conn,full⟩
  obtain ⟨valid,done,_⟩ := execute_spec conn (strategy Test.metricTest)
  obtain ⟨tree,root,⟨account⟩⟩ := (execution_record oracle).pruned done
    (ready_end oracle).ok.chain valid.budget (settled_end oracle) (charges_end oracle)
  refine ⟨tree,root,?_⟩
  intro O built contains
  obtain ⟨ledger⟩ := execution_ledger oracle built contains
  unfold H
  rw [prize_eq i tree.distinct,prize_eq i built.distinct]
  exact prize_guarantee parameters_valid account ledger.comparison

/-- The prize guarantee needed by the reduction. This interface speaks
only about the rooted output and its cost, with no internal accounts. -/
def Satisfies (f : Second.PrizeSolver) : Prop :=
  ∀ i : Input, Connected i.G → Purchase.Complete i.G →
    let H := f i
    Builds i.G H.vertices H.edges ∧ i.root ∈ H.vertices ∧
    ∀ O : Tree, Builds i.G O.vertices O.edges → i.root ∈ O.vertices →
      H.cost ≤ 2 * (total (@prize baseScale i) H.vertices -
        total (@prize baseScale i) O.vertices + (1-explicit.kappa)*O.cost)

theorem actual_satisfies : Satisfies (solve Test.metricTest) :=
  fun i c h => @rooted_comparison knobs baseScale i c h

theorem Satisfies.wins {f : Second.PrizeSolver} (cert : Satisfies f) : Second.Wins f := by
  intro i B k O ready full guess pos threshold
  obtain ⟨tree,_,compare⟩ := cert i ready.connected full
  have root : i.root ∈ O.vertices := ready.fixed List.mem_cons_self
  have h := compare O ready.optimal.1.tree root
  rw [@prize_eq knobs baseScale i _ tree.distinct,
      @prize_eq knobs baseScale i _ ready.optimal.1.tree.distinct] at h
  exact ⟨ready,full,guess,pos,tree,i.priceNonneg,threshold,h⟩

end KMST.PrizeFlow
