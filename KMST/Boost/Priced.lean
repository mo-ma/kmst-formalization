import KMST.Boost.PrizeCosts
import KMST.PrizeFlow.Solve

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

namespace Priced
open PrizeFlow

section
variable [amount : PrizeScale]

def invoke (test : PrizeFlow.Test) (i : Input) :=
  output i (execute i (strategy test)).1.data

theorem invoke_spec {test : PrizeFlow.Test} (tests : Tests test) (h : Instance i B k O) :
    let t := invoke test i
    Builds i.G t.vertices t.edges ∧ i.root ∈ t.vertices ∧
    t.cost ≤ 2*(amount.coeff*mass (run i).trace (assigned i t.vertices) -
      amount.coeff*mass (run i).trace (assigned i O.vertices)+(1-explicit.kappa)*O.cost) := by
  have oracle : Oracle test i := ⟨tests,h.ready.connected,h.complete⟩
  obtain ⟨valid,done,_⟩ := execute_spec oracle.conn (strategy test)
  obtain ⟨tree,root,⟨account⟩⟩ := (execution_record oracle).pruned done
    (ready_end oracle).ok.chain valid.budget (settled_end oracle) (charges_end oracle)
  obtain ⟨ledger⟩ := execution_ledger oracle h.ready.optimal.1.tree
    (h.ready.fixed List.mem_cons_self)
  exact ⟨tree,root,prize_guarantee parameters_valid account ledger.comparison⟩

end

@[reducible] def factorAt (u : Rat) : PrizeScale := ⟨max 0 (prizeRate u),by rw [Rat.max_def];split <;> grind⟩

theorem factorAt_eq {u : Rat} (nn : 0 ≤ u) : (factorAt u).coeff = prizeRate u := by
  have pos : 0 ≤ prizeRate u := div_nn (by decide +kernel : 0 < 1+η) (by grind)
  change max 0 (prizeRate u) = _
  rw [Rat.max_def];split <;> grind

def propose (test : PrizeFlow.Test) : Propose := fun i u =>
  invoke (amount := factorAt u) test i

theorem offers {test : PrizeFlow.Test} (tests : Tests test) (h : Instance i B k O)
    (o : Opening i B k) : Offers i B (propose test) := by
  intro u nn _
  obtain ⟨tree,_,bound⟩ := invoke_spec (amount := factorAt u) tests h
  rw [factorAt_eq nn] at bound
  exact ⟨tree,h.premium o nn tree bound⟩

end Priced
end KMST.Boost
