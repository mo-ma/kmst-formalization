import KMSTRAM.BranchRun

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

namespace UnionRun
variable (h : UnionRun src x i s E)
include h

theorem voters (list : Fast src x (fun j => row Data.atom (us j))) (ok : ∀ j, us j ⊆ (i j).vertices) :
    Fast src x (fun j => row Data.atom (PrizeFlow.voters (i j) (s j) (E j) (us j))) := by
  have touched := h.touched list ok
  have sub := h.inside touched
  exact touched.dfilter h.space (fun j u => u != (i j).root)
    ((Decides.eq (Fast.id _ _).snd sub.node).neg.congr (by simp))

theorem draw (data : Fast src x (fun j => rowData (i j).G.n (r j)))
    (ok : ∀ j, Aligned (i j) (s j) (bs j) (r j)) :
    Fast src x (fun j => row (weighted (optional Data.atom))
      (PrizeFlow.ballot (i j) (s j) (E j) (r j)).draw) := by
  let p j := PrizeFlow.ballot (i j) (s j) (E j) (r j)
  let xs j := (p j).incoming
  let ix (m : Slots xs) := m.1
  have list : Fast src x (fun j => row Data.atom (xs j)) :=
    h.voters data.snd.fst (fun j => (ok j).now.sub)
  have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (.atom (item xs m)))
  have sub := h.inside list
  have val := sub.balance (fun m => (ok m.1).now.reg) (arg.fst.comp (list.pull ix))
    arg.snd (fun m => (ok m.1).now.sub (voter_iff.mp (item_mem xs m)).1)
  have amt : Fraction src x (fun j => (p j).amount) :=
    (h.pool (Fraction.const _ _ 0)).congr (fun j => (ballot_amount (ok j) (E j)).symm)
  have prob := val.div ((amt.pull ix).comp arg.fst)
  have weightedList := list.map (list.len h.space) (weighted (optional Data.atom))
    (fun j u => (⟨some u,(p j).funds u / (p j).amount⟩ : Support.Weight (Option Nat)))
    (arg.snd.some.pair prob.run)
  have test : Decides src x (fun j => (p j).root || (p j).incoming.isEmpty) :=
    (h.reaches.or (Decides.eq list.length (Fast.const _ _ 0))).congr (by
      simp [xs,p,PrizeFlow.ballot])
  exact test.select (row (weighted (optional Data.atom))) (a := fun _ => Support.pureRow none)
    (Fast.fixed _ _ _) weightedList

theorem live : Decides src x (fun j => PrizeFlow.live (i j) (s j) (E j) 0) := by
  have pos := Decides.price (Fraction.const _ _ 0) (h.pool (Fraction.const _ _ 0))
  exact (h.reaches.or pos).congr (by simp [PrizeFlow.live])

theorem elect {opt : ι → Option Nat} (data : Fast src x (fun j => rowData (i j).G.n (r j)))
    (valid : ∀ j, (r j).reps ⊆ (i j).vertices)
    (pick : Fast src x (fun j => optional Data.atom (opt j))) :
    Fast src x (fun j => rowData (i j).G.n (PrizeFlow.elect (i j) (s j) (E j) (r j) (opt j))) := by
  have keep := h.keep data.snd.fst valid
  have reps := h.live.select (row Data.atom)
    ((pick.defaultVal h.node).cons keep (keep.len h.space)) keep
  exact data.fst.pair (reps.pair data.snd.snd)

theorem cast (data : Fast src x (fun j => rowData (i j).G.n (r j)))
    (ok : ∀ j, Aligned (i j) (s j) (bs j) (r j)) :
    Fast src x (fun j => row (weighted (rowData (i j).G.n))
      (PrizeFlow.cast (i j) (s j) (E j) (r j))) := by
  let xs j := (PrizeFlow.ballot (i j) (s j) (E j) (r j)).draw
  let ix (m : Slots xs) := m.1
  have arg := Fast.id (fun m : Slots xs => src m.1)
    (fun m => .pair (x m.1) (weighted (optional Data.atom) (item xs m)))
  have choices := h.draw data ok
  exact choices.pushRow h.space (fun j => (i j).G.n) (fun j => PrizeFlow.elect (i j) (s j) (E j) (r j))
    ((h.inside choices).elect (arg.fst.comp (data.pull ix)) (fun m => (ok m.1).now.sub) arg.snd.fst)

end UnionRun
end KMST.RAM
