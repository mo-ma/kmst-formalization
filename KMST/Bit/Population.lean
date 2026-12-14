import KMST.Bit.Alarm
import KMST.PrizeFlow.Final

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.Bit
open Growth PrizeFlow Support

structure StateFit (i : Input) (d n : Nat) (s : PrizeFlow.State Population) : Prop where
  pos : 0 < d
  bound : d ≤ 2^n
  edges : ∀ e ∈ i.G.edges, On d n e.weight
  budget : BudgetFit i d n s.budget
  shadow : Funds d n s.shadow
  bands : ∀ x ∈ s.data.bands, BandFit d n x
  prior : ∀ w ∈ s.data.rows, ∀ u, On d n (w.item.prior u)

variable {i : Input} {d n m p f : Nat} {s : PrizeFlow.State Population}
  {test : PrizeFlow.Test} {x : Band} {r : Row} {E : PrizeFlow.Set}

theorem StateFit.widen (fit : StateFit i d n s) (pos : 0 < f) (le : f ≤ 2^m) :
    StateFit i (d*f) (n+m) s := by
  refine ⟨Nat.mul_pos fit.pos pos,?_,fun _ he => (fit.edges _ he).widen le,
    fit.budget.widen le,fit.shadow.widen le,fun _ h => (fit.bands _ h).widen le,
    fun _ h _ => (fit.prior _ h _).widen le⟩
  rw [Nat.pow_add];exact Nat.mul_le_mul fit.bound le

theorem StateFit.mono (fit : StateFit i d n s) (le : n ≤ m) : StateFit i d m s :=
  ⟨fit.pos,Nat.le_trans fit.bound (Nat.pow_le_pow_right (by decide) le),
    fun _ he => (fit.edges _ he).mono le,fit.budget.mono le,fit.shadow.mono le,
    fun _ h => (fit.bands _ h).mono le,fun _ h _ => (fit.prior _ h _).mono le⟩

theorem StateFit.time (fit : StateFit i d n s) (len : s.data.bands.length ≤ 2^p)
    (al : Aligned i s.budget.cash s.data.bands r) (v : Nat) :
    On d (n+p) (r.time v) := by
  apply On.sum
  · intro a ha
    split
    · exact (fit.bands _ (al.bands ▸ List.mem_map_of_mem ha)).1
    · exact .zero _ _
  · rw [← al.bands,List.length_map] at len
    exact len

theorem StateFit.labels (fit : StateFit i d n s) (len : s.data.bands.length ≤ 2^p)
    (al : Aligned i s.budget.cash s.data.bands r) (v : Nat) :
    On d (n+p) (r.labels v) := by
  rw [Row.labels];split
  · exact .zero _ _
  · exact fit.time len al v

theorem StateFit.account (fit : StateFit i d n s) (len : s.data.bands.length ≤ 2^p)
    (al : Aligned i s.budget.cash s.data.bands r) (v : Nat) :
    On d (n+p+1) (PrizeFlow.account i s.budget.cash r v) := by
  unfold PrizeFlow.account History.exclude
  split
  · exact .zero _ _
  refine (fit.time len al v).plus ?_
  unfold balance;split
  · exact (fit.budget.funds _).mono (Nat.le_add_right _ _)
  · exact .zero _ _

theorem StateFit.discount (fit : StateFit i d n s) (len : s.data.bands.length ≤ 2^p)
    (bound : i.G.n+1 ≤ 2^p) (E : PrizeFlow.Set) :
    On d (n+p+1+p) (PrizeFlow.D i s.data.bands E) :=
  On.sum (fun _ h => (fit.bands _ h).drop bound E) len

theorem state_start (test : PrizeFlow.Test) (pos : 0 < d) (le : d ≤ 2^n)
    (edges : ∀ e ∈ i.G.edges, On d n e.weight) (funds : ∀ v, On d n (prize i v)) :
    StateFit i d n (PrizeFlow.initial i (strategy test)) := by
  refine ⟨pos,le,edges,⟨funds,.zero _ _,fun _ => .zero _ _,by simp [PrizeFlow.initial,
    Budget.beginWith],by simp [PrizeFlow.initial,Budget.beginWith]⟩,fun _ => .zero _ _,?_,?_⟩
  · intro _ h;contradiction
  intro w hw v
  change w ∈ (openRows i).rows at hw
  simp only [openRows,pureRow,List.mem_singleton] at hw
  subst w
  exact .zero _ _

end KMST.Bit
