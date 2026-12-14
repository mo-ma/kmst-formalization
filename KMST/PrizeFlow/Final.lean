import KMST.PrizeFlow.Ancestor

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth Support

variable {test : Test} {i : Input} {s : State Population} {e : Event}

theorem Ready.step (ready : Ready test i s) (oracle : Oracle test i)
    (ok : Valid i s) (ev : event i (strategy test) s = some e) :
    Ready test i (applyEvent i (strategy test) s e) := by
  have sel := selected ev
  cases e with
  | ordinary z =>
    obtain ⟨clk,prior⟩ := sel
    obtain ⟨new,history⟩ := ready.ok.ordinary ok.budget.regular ok.cap clk
    refine ⟨new,?_⟩
    intro y hy
    obtain ⟨w,hw,frames,_,ancestor⟩ := history _ hy
    have eq : (applyEvent i (strategy test) s (.ordinary z)).data.bands =
        addBand s.budget.cash z.time s.data.bands := by
      change (ordinary i s.budget.cash s.data z).bands = _
      rw [ordinary];cases z.item <;> rfl
    rw [eq]
    refine (ready.rows _ hw).ordinary ready.ok.chain (ready.ok.aligned _ hw)
      (affordable clk ok.cap).1 frames ancestor ?_
    intro pos
    exact ready.no oracle (prior.resolve_left (by grind)) hw
  | extra o =>
    obtain ⟨hit,_,valid,pos⟩ := sel
    have cert := ready.proposal oracle (Option.filter_eq_some_iff.mp hit).1
    obtain ⟨new,_,history⟩ := ready.ok.purchase_spec ok.budget.regular ok.shadow valid
      cert.active pos.2 cert.price
    refine ⟨new,?_⟩
    intro y hy
    obtain ⟨w,hw,c,hc,eq⟩ := history _ hy
    rw [eq]
    exact (ready.rows _ hw).purchase ready.ok.chain (ready.ok.aligned _ hw) valid
      cert.active (ready.ok.legal cert.active pos.2 cert.price w hw)
      beta_pos parameters_valid.beta_bounds.2 hc

theorem ready_end (oracle : Oracle test i) : Ready test i (execute i (strategy test)).1 :=
  execute_induction (R := Ready test i) (initial_ready i test)
    (fun _ _ valid ready ev => ready.step oracle valid ev)

theorem Aligned.end_account {a : Budget} {bs : List Band} {r : Row}
    (al : Aligned i a.cash bs r) (done : PrizeFlow.Complete i a.cash) :
    PrizeFlow.account i a.cash r = r.labels := by
  funext v
  by_cases mem : v ∈ r.reps
  · have eq : a.cash.color v = a.cash.color i.root :=
      (done _ (al.now.sub mem)).trans al.now.reg.rooted.symm
    have h := al.now.unique mem al.now.root eq
    rw [PrizeFlow.account,History.exclude,if_pos h,Row.labels,if_pos mem]
  · have ne : v ≠ i.root := by intro eq;subst v;exact mem al.now.root
    simp [PrizeFlow.account,History.exclude,Row.labels,balance,mem,ne,Rat.add_zero]

theorem execution_ledger (oracle : Oracle test i) {O : Tree}
    (tree : Builds i.G O.vertices O.edges) (root : i.root ∈ O.vertices) :
    let a := (execute i (strategy test)).1.budget
    Nonempty (Accounts.Ledger explicit a.locked O.cost
      (prices.coeff * mass (run i).trace (assigned i O.vertices))) := by
  obtain ⟨ok,done,no,_⟩ := execute_spec oracle.conn (strategy test)
  have ready := ready_end oracle
  have book := ready.ok.books O.vertices tree.distinct
    (fun _ h => List.mem_range.mpr (tree.valid _ h))
  apply ok.budget.ledger (O := O) ok.cap done tree root book
  intro w hw
  rw [onSet,(ready.ok.aligned w hw).end_account done]
  exact ready.negative oracle no hw O tree root

end KMST.PrizeFlow
