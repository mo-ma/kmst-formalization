import KMST.Bit.Cash

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.Bit
open Growth PrizeFlow

variable {i : Input} {d n m p : Nat} {a : Budget} {b v : Rat} {z : Alarm}

theorem BudgetFit.advance (fit : BudgetFit i d n a) (bound : i.G.n+1 ≤ 2^p)
    (time : On d n v) : BudgetFit i d (n+p+1) (a.advance i v) := by
  refine ⟨(fit.funds.spend time).mono (by omega),fit.locked.mono (by omega),
    ?_,?_,fun _ h => (fit.receipts _ h).mono (by omega)⟩
  · intro q
    rw [Budget.advance,mass_extend,Growth.rate_eq,Rat.mul_comm v]
    exact ((fit.masses q).mono (Nat.le_add_right _ p)).plus
      (time.times (Nat.le_trans (count_cap _ _ _) bound))
  intro x hx
  rcases List.mem_append.mp hx with new|old
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp new
    exact time.mono (by omega)
  exact (fit.trace _ old).mono (by omega)

theorem BudgetFit.add (fit : BudgetFit i d n a) (bound : i.G.n+1 ≤ 2^p)
    (E : PrizeFlow.Set) (drop : On d n v) (bonus : On d n (b*v)) :
    BudgetFit i d (n+p+2) (a.add i E b v) := by
  refine ⟨(fit.funds.merge bound E bonus).mono (by omega),?_,
    fun _ => (fit.masses _).mono (by omega),fun _ h => (fit.trace _ h).mono (by omega),?_⟩
  · apply On.plus (fit.locked.mono (show n ≤ n+p+1 by omega))
    unfold frozen;split
    · exact fit.funds.pool bound E bonus
    · exact .zero _ _
  intro e he
  rcases List.mem_cons.mp he with rfl|old
  · exact drop.mono (by omega)
  exact (fit.receipts _ old).mono (by omega)

theorem BudgetFit.act (fit : BudgetFit i d n a) (bound : i.G.n+1 ≤ 2^p)
    (time : On d n z.time) : BudgetFit i d (n+p+1+p+2) (PrizeFlow.act i a z explicit.beta) := by
  have next := fit.advance bound time
  rw [PrizeFlow.act]
  cases z.item with
  | payer => exact next.mono (by omega)
  | edge e => exact next.add bound _ (.zero _ _) (by rw [Rat.mul_zero];exact .zero _ _)

theorem BudgetFit.proposal (fit : BudgetFit i d n a)
    (cost : ∀ e ∈ i.G.edges, On d n e.weight) (bound : i.G.n+1 ≤ 2^p)
    (mem : z ∈ agenda i a) :
    ∃ f : Nat, 0 < f ∧ f ≤ 2^p ∧ On (d*f) (n+1) z.time := by
  have one : 1 ≤ 2^p := Nat.pow_pos (by decide)
  rcases List.mem_append.mp mem with edge|exp
  · obtain ⟨e,he,hz⟩ := List.mem_filterMap.mp edge
    have sl : On d (n+1) (slack i a.trace (.edge e)) :=
      (cost _ (List.mem_filter.mp he).1).minus (fit.masses _)
    unfold propose alarm at hz
    split at hz
    · cases hz;exact ⟨1,Nat.zero_lt_one,one,.zero _ _⟩
    split at hz
    · next pos =>
      cases hz
      rw [Growth.rate_eq] at pos
      change ∃ f : Nat, 0 < f ∧ f ≤ 2^p ∧ On (d*f) (n+1)
        (slack i a.trace (.edge e) / rate (group i a.cash) ((Resource.edge e).meter i))
      rw [Growth.rate_eq]
      exact ⟨_,Rat.natCast_pos.mp pos,Nat.le_trans (count_cap _ _ _) bound,
        sl.divide (Rat.natCast_pos.mp pos)⟩
    contradiction
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp exp
  refine ⟨1,Nat.zero_lt_one,one,?_⟩
  rw [Nat.mul_one]
  exact (fit.funds u).mono (Nat.le_succ _)

end KMST.Bit
