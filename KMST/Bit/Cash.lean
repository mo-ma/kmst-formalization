import KMST.Bit.Ordinary
import KMST.PrizeFlow.Decide

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.Bit
open Growth PrizeFlow

def Funds (d n : Nat) (s : Cash) := ∀ v, On d n (s.funds v)
def BandFit (d n : Nat) (x : Band) :=
  On d n x.width ∧ Funds d n x.original ∧ Funds d n x.part

structure BudgetFit (i : Input) (d n : Nat) (a : Budget) : Prop where
  funds : Funds d n a.cash
  locked : On d n a.locked
  masses : ∀ q, On d n (mass a.trace q)
  trace : ∀ x ∈ a.trace, On d n x.2
  receipts : ∀ e ∈ a.receipts, On d n e.drop

variable {i : Input} {d n m p f : Nat} {s : Cash} {E : PrizeFlow.Set} {a : Budget}
  {b v : Rat} {x : Band}

theorem Funds.mono (cash : Funds d n s) (le : n ≤ m) : Funds d m s :=
  fun _ => (cash _).mono le

theorem Funds.widen (cash : Funds d n s) (le : f ≤ 2^m) : Funds (d*f) (n+m) s :=
  fun _ => (cash _).widen le

theorem Funds.spend (cash : Funds d n s) (time : On d n v) :
    Funds d (n+1) (PrizeFlow.spend s v) := by
  intro u
  unfold PrizeFlow.spend
  dsimp only
  split
  · exact (cash u).minus time
  · exact .zero _ _

theorem Funds.pool (cash : Funds d n s) (bound : i.G.n+1 ≤ 2^p)
    (E : PrizeFlow.Set) (bonus : On d n b) : On d (n+p+1) (PrizeFlow.pool i s E b) := by
  apply On.plus _ (bonus.mono (Nat.le_add_right _ _))
  apply On.sum
  · intro v _
    split
    · exact cash v
    · exact .zero _ _
  · rw [Input.vertices,List.length_range];omega

theorem Funds.merge (cash : Funds d n s) (bound : i.G.n+1 ≤ 2^p)
    (E : PrizeFlow.Set) (bonus : On d n b) :
    Funds d (n+p+1) (PrizeFlow.merge i s E b) := by
  intro u
  simp only [PrizeFlow.merge,retained]
  split
  · split
    · split
      · exact .zero _ _
      · exact cash.pool bound E bonus
    · exact .zero _ _
  · exact (cash u).mono (by omega)

theorem BandFit.mono (fit : BandFit d n x) (le : n ≤ m) : BandFit d m x :=
  ⟨fit.1.mono le,fit.2.1.mono le,fit.2.2.mono le⟩

theorem BandFit.widen (fit : BandFit d n x) (le : f ≤ 2^m) : BandFit (d*f) (n+m) x :=
  ⟨fit.1.widen le,fit.2.1.widen le,fit.2.2.widen le⟩

theorem BandFit.join (fit : BandFit d n x) (bound : i.G.n+1 ≤ 2^p) (E : PrizeFlow.Set) :
    BandFit d (n+p+1) (Band.join i E x) :=
  ⟨fit.1.mono (by omega),fit.2.1.mono (by omega),fit.2.2.merge bound E (.zero _ _)⟩

theorem team_cap (i : Input) (s : Cash) : (team i s).length ≤ i.G.n+1 := by
  rw [team,List.length_cons]
  have le := List.length_filter_le (fun v => decide (0 < s.funds v)) i.vertices
  unfold paying
  simpa only [Input.vertices,List.length_range] using Nat.succ_le_succ le

theorem count_cap (i : Input) (s : Cash) (q : Growth.Test) :
    (group i s).countP q ≤ i.G.n+1 := by
  rw [List.countP_eq_length_filter]
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [group,List.length_map]
  exact team_cap _ _

theorem BandFit.drop (fit : BandFit d n x) (bound : i.G.n+1 ≤ 2^p) (E : PrizeFlow.Set) :
    On d (n+p+1) (Band.drop i E x) := by
  have cap : x.count i E ≤ 2^p :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (team_cap _ _) bound)
  exact (fit.1.times cap).minus (fit.1.mono (Nat.le_add_right _ _))

theorem BudgetFit.widen (fit : BudgetFit i d n a) (le : f ≤ 2^m) :
    BudgetFit i (d*f) (n+m) a :=
  ⟨fit.funds.widen le,fit.locked.widen le,fun _ => (fit.masses _).widen le,
    fun _ h => (fit.trace _ h).widen le,fun _ h => (fit.receipts _ h).widen le⟩

theorem BudgetFit.mono (fit : BudgetFit i d n a) (le : n ≤ m) : BudgetFit i d m a :=
  ⟨fit.funds.mono le,fit.locked.mono le,fun _ => (fit.masses _).mono le,
    fun _ h => (fit.trace _ h).mono le,fun _ h => (fit.receipts _ h).mono le⟩

end KMST.Bit
