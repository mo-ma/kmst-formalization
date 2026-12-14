import KMST.PrizeFlow.Expand
import KMST.Moving.Solve

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The one-purchase approximation, parameterized solely by the changed-label
metric test. No program-time conclusion is inferred from these cost inequalities. -/
namespace KMST.PrizeFlow
open Growth

def solve (test : Test) (i : Input) :=
  output i (execute i (strategy test)).1.data

theorem wins {test : Test} (tests : Tests test) : Second.Wins (solve test) := by
  intro i B k O ready complete guess pos threshold
  have oracle : Oracle test i := ⟨tests,ready.connected,complete⟩
  obtain ⟨valid,done,_⟩ := execute_spec oracle.conn (strategy test)
  obtain ⟨tree,_,⟨account⟩⟩ := (execution_record oracle).pruned done
    (ready_end oracle).ok.chain valid.budget (settled_end oracle) (charges_end oracle)
  have root : i.root ∈ O.vertices := ready.fixed List.mem_cons_self
  obtain ⟨ledger⟩ := execution_ledger oracle ready.optimal.1.tree root
  exact ⟨ready,complete,guess,pos,tree,i.priceNonneg,threshold,
    prize_guarantee parameters_valid account ledger.comparison⟩

def algorithm (test : Test) (G : Graph) (k : Nat) :=
  (Second.plan Moving.solve (solve test) G k 0 (fun _ => 0)).answer G k
    (Driver.keys G.n (bits (G.encode k)) Driver.limit)

theorem approximation {test : Test} (tests : Tests test) {G : Graph} {k : Nat}
    (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    Approx G k (algorithm test G k) :=
  Moving.approximation (wins tests) conn pos cap 0 (fun _ => 0)

end KMST.PrizeFlow
