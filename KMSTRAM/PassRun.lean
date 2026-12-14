import KMSTRAM.Events

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.RAM
open Growth PrizeFlow Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {s u₁ : ι → Cash} {d : ι → Rat} {us vs : ι → List Nat} {v : ι → Nat}
  {E : ι → PrizeFlow.Set} {a : ι → Budget} {b : ι → Band} {bs : ι → List Band}
  {r : ι → Row} {rs : ι → List (Support.Weight Row)} {f : ι → PrizeFlow.Frame}
  {o : ι → Offer} {es : ι → List Edge} {e : ι → Edge}
  {z : ι → Alarm} {pop : ι → Population} {st : ι → PrizeFlow.State Population}

theorem Decides.dselect {α : Type} {P : ι → Prop} [DecidablePred P]
    (h : Decides src x P) (enc : ι → α → Data) {a b : ι → α}
    (yes : Fast src x (fun j => enc j (a j))) (no : Fast src x (fun j => enc j (b j))) :
    Fast src x (fun j => enc j (if P j then a j else b j)) :=
  (h.branch yes no).congr (by intro j;split <;> rfl)

theorem Fast.doneOne {α : Type} {enc : ι → α → Data} {u : ι → α}
    (h : Fast src x (fun j => enc j (u j))) : Fast src x (fun j => row (enc j) [u j]) :=
  h.dcons (xs := fun _ => []) (Fast.fixed _ _ (row Data.atom [])) (Bound.const _ 0)

theorem Bank.retain (h : Bank src x i s) (list : Fast src x (fun j => row Data.atom (us j)))
    (valid : ∀ j, us j ⊆ (i j).vertices) :
    Fast src x (fun j => row Data.atom (PrizeFlow.retain (i j) (s j) (us j))) := by
  have sub := h.slots list
  have c := sub.color (Fast.id _ _).snd (fun m => valid m.1 (item_mem us m))
  have test := Decides.mem c sub.team (sub.team.len sub.space)
  refine list.dfilter h.space (fun j v => decide ((s j).color v ∈ PrizeFlow.team (i j) (s j))) ?_
  exact test.congr (by simp)

theorem Bank.addBand (h : Bank src x i s) (dt : Fraction src x d)
    (list : Fast src x (fun j => row (bandData (i j).G.n) (bs j))) :
    Fast src x (fun j => row (bandData (i j).G.n) (PrizeFlow.addBand (s j) (d j) (bs j))) := by
  have last : Fast src x (fun j => bandData (i j).G.n ⟨d j,s j,s j⟩) := dt.run.pair h.money
  exact (Decides.price (Fraction.const _ _ 0) dt).dselect (fun j => row (bandData (i j).G.n))
    (list.dappend last.doneOne h.space) list

theorem Bank.pass (h : Bank src x i s) (dt : Fraction src x d)
    (data : Fast src x (fun j => rowData (i j).G.n (r j)))
    (ok : ∀ j, (r j).reps ⊆ (i j).vertices) :
    Fast src x (fun j => rowData (i j).G.n (PrizeFlow.pass (i j) (s j) (d j) (r j))) := by
  have spent : Bank src x i (fun j => PrizeFlow.spend (s j) (d j)) := ⟨h.toProblem,h.spend dt.run⟩
  have last : Fast src x (fun j => frameData (i j).G.n ⟨⟨d j,s j,s j⟩,(r j).reps⟩) :=
    (dt.run.pair h.money).pair data.snd.fst
  have pos := Decides.price (Fraction.const _ _ 0) dt
  have fs := pos.dselect (fun j => row (frameData (i j).G.n))
    (data.fst.dappend last.doneOne h.space) data.fst
  have old := pos.dselect (fun j => heights (i j).G.n) (h.labelsOf data) data.snd.snd
  exact fs.pair ((spent.retain data.snd.fst ok).pair old)

theorem Bank.wait (h : Bank src x i s) (dt : Fraction src x d)
    (data : Fast src x (fun j => popData (i j).G.n (pop j)))
    (ok : ∀ j, ∀ w ∈ (pop j).rows, w.item.reps ⊆ (i j).vertices) :
    Fast src x (fun j => popData (i j).G.n (PrizeFlow.wait (i j) (s j) (d j) (pop j))) := by
  let xs j := (pop j).rows
  let ix (m : Slots xs) := m.1
  have arg := Fast.id (fun m : Slots xs => src m.1)
    (fun m => .pair (x m.1) (weighted (rowData (i m.1).G.n) (item xs m)))
  have list := data.fst.snd
  have passed := (h.slots list).pass ((dt.pull ix).comp arg.fst) arg.snd.fst
    (fun m => ok _ _ (item_mem xs m))
  have rest := list.dmap (list.dlen h.space) (fun j => weighted (rowData (i j).G.n))
    (fun j => Support.Weight.map (PrizeFlow.pass (i j) (s j) (d j))) (passed.pair arg.snd.snd)
  exact ((h.addBand dt data.fst.fst).pair rest).pair data.snd

end KMST.RAM
