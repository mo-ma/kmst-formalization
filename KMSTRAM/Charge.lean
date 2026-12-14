import KMSTRAM.Labels

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param
set_option autoImplicit false

theorem amount_as_sum (l : Charges) (q : Growth.Test) :
    amount l q =
      ⟨total (fun a => if q a.1 then a.2.base else 0) l,
       total (fun a => if q a.1 then a.2.slope else 0) l⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨u,d⟩ := a
    rw [amount,total,total,ih]
    cases q u <;> simp [Search.Form.plus,Rat.zero_add]

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {n : ι → Nat}
  {ts : ι → Charges} {ls : ι → List Site} {i : ι → Input} {q : ι → Growth.Test}

theorem Fast.amount (h : Fast src x (fun j => row (charge (n j)) (ts j)))
    (s : Space src x) (q : ι → Growth.Test)
    (test : Decides (fun j : Slots ts => src j.1)
      (fun j => .pair (x j.1) (siteData (n j.1) (item ts j).1))
      (fun j => q j.1 (item ts j).1)) :
    Fast src x (fun j => form (Param.amount (ts j) (q j))) := by
  have arg := Fast.id (fun j : Slots ts => src j.1)
    (fun j => .pair (x j.1) (charge (n j.1) (item ts j)))
  have sel := test.comp (arg.fst.pair arg.snd.fst)
  have zero := Fast.fixed (fun j : Slots ts => src j.1)
    (fun j => Data.pair (x j.1) (charge (n j.1) (item ts j))) (fraction 0)
  have top := h.dtotal s (fun j a => if q j a.1 then a.2.base else 0)
    ((sel.branch arg.snd.snd.fst zero).congr (by intro j;dsimp only;split <;> rfl))
  have slope := h.dtotal s (fun j a => if q j a.1 then a.2.slope else 0)
    ((sel.branch arg.snd.snd.snd zero).congr (by intro j;dsimp only;split <;> rfl))
  exact (top.run.pair slope.run).congr (by intro j;rw [amount_as_sum];rfl)

theorem Fast.rate (h : Fast src x (fun j => row (siteData (n j)) (ls j)))
    (s : Space src x) (q : ι → Growth.Test)
    (test : Decides (fun j : Slots ls => src j.1)
      (fun j => .pair (x j.1) (siteData (n j.1) (item ls j)))
      (fun j => q j.1 (item ls j))) :
    Fraction src x (fun j => Growth.rate (ls j) (q j)) := by
  refine h.dtotal s (fun j a => if q j a then 1 else 0) ?_
  refine (test.branch (Fast.fixed _ _ (fraction 1)) (Fast.fixed _ _ (fraction 0))).congr ?_
  intro j
  dsimp only
  split <;> rfl

theorem Problem.notRoot {u : ι → Site} (h : Problem src x i)
    (site : Fast src x (fun j => siteData (i j).G.n (u j))) :
    Decides src x (fun j => nonroot (i j) (u j)) :=
  (site.testSide h.order h.data.snd.fst (fun j => (i j).validRoot)).neg.congr (by simp [nonroot])

theorem Problem.owned {u : ι → Site} {v : ι → Nat} (h : Problem src x i)
    (site : Fast src x (fun j => siteData (i j).G.n (u j)))
    (key : Fast src x (fun j => .atom (v j))) :
    Decides src x (fun j => owner (i j) (v j) (u j)) :=
  ((h.notRoot site).and (Decides.eq site.fst key)).congr (by simp [owner])

theorem Fast.ownedAmount {v : ι → Nat} (h : Problem src x i)
    (l : Fast src x (fun j => row (charge (i j).G.n) (ts j)))
    (key : Fast src x (fun j => .atom (v j))) :
    Fast src x (fun j => form (Param.amount (ts j) (owner (i j) (v j)))) := by
  refine l.amount h.space (fun j => owner (i j) (v j)) ?_
  let ix (m : Slots ts) := m.1
  have arg := Fast.id (fun m : Slots ts => src m.1)
    (fun m => .pair (x m.1) (siteData (i m.1).G.n (item ts m).1))
  have root := arg.fst.comp (h.data.snd.fst.pull ix)
  have cut := arg.snd.testSide (h.order.pull ix) root (fun m => (i m.1).validRoot)
  have same := Decides.eq arg.snd.fst (arg.fst.comp (key.pull ix))
  exact (cut.neg.and same).congr (by simp [owner,nonroot,ix])

end KMST.RAM
