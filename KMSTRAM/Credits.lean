import KMSTRAM.Parcels

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {u : ι → Input} {B z q : ι → Rat} {b : ι → Bool} {r : ι → Search.Result}
  {a : ι → Tree} {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel}

open Second Purchase

theorem Fast.traceMass {tr : ι → Trace} (list : Fast src x (fun j => row (payment (n j)) (tr j)))
    (s : Space src x) (test : ι → Growth.Test)
    (decision : Decides (fun m : Slots tr => src m.1)
      (fun m => .pair (x m.1) (payment (n m.1) (item tr m)))
      (fun m => test m.1 (item tr m).1)) : Fraction src x (fun j => mass (tr j) (test j)) := by
  have arg := Fast.id (fun m : Slots tr => src m.1)
    (fun m => .pair (x m.1) (payment (n m.1) (item tr m)))
  refine list.dtotal s (fun j => term (test j)) ?_
  exact decision.select fraction arg.snd.snd (Fast.fixed _ _ (fraction 0))

theorem Problem.parcelTest {d : ι → Site} (h : Problem src x i)
    (valid : ∀ j, (i j).fixed ⊆ (i j).vertices) (key : Fast src x (fun j => parcel (c j)))
    (good : ∀ j, ParcelOK (i j).G.n (c j)) (site : Fast src x (fun j => siteData (i j).G.n (d j))) :
    Decides src x (fun j => (c j).test (i j) (d j)) := by
  have before := key.snd.snd
  have nodes := key.fst.snd.fst
  have prior := site.clearOf h.order before (before.len h.space) (fun j => (good j).2)
  have fixed := site.clearOf h.order h.fixed (h.fixed.len h.space)
    (fun j _ hv => List.mem_range.mp (valid j hv))
  have seen := site.clearOf h.order nodes (nodes.len h.space) (fun j => (good j).1)
  exact (prior.and (fixed.and seen.neg)).congr (by simp [Parcel.test,Parcel.nodes,discount,mandatory])

theorem Problem.good (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (key : Fast src x (fun j => parcel (c j))) (ok : ∀ j, ParcelOK (i j).G.n (c j)) :
    Decides src x (fun j => ((c j).quote (i j)).good) := by
  let tr j := (run (i j)).trace
  let ix (m : Slots tr) := m.1
  have arg := Fast.id (fun m : Slots tr => src m.1)
    (fun m => .pair (x m.1) (payment (i m.1).G.n (item tr m)))
  have sub := (h.pull ix).comp arg.fst (h.trace.dslots h.space)
  have test := sub.parcelTest (fun m => valid m.1) (arg.fst.comp (key.pull ix))
    (fun m => ok m.1) arg.snd.fst
  have credit := h.trace.traceMass h.space (fun j => (c j).test (i j)) test
  have bill := (key.fst.partCost h.space).add (key.snd.fst.snd.snd.price h.space)
  have gain := credit.sub (bill.div (.const _ _ 2))
  exact (Decides.priceLE (.const _ _ 0) gain).congr
    (by simp [Piece.good,Piece.gain,Piece.bill,Parcel.quote])

theorem Problem.sort (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (list : Fast src x (fun j => row parcel (ps j))) (ok : ∀ j, ∀ c ∈ ps j, ParcelOK (i j).G.n c) :
    Fast src x (fun j => row parcel (Purchase.sort (i j) (ps j))) := by
  let ix (m : Slots ps) := m.1
  have arg := Fast.id (fun m : Slots ps => src m.1) (fun m => .pair (x m.1) (parcel (item ps m)))
  have sub := (h.pull ix).comp arg.fst (list.slots h.space)
  have test := sub.good (fun m => valid m.1) arg.snd (fun m => ok m.1 _ (item_mem ps m))
  have len := list.len h.space
  have l := list.filter len (fun j p => (p.quote (i j)).good) test
  have r := list.filter len (fun j p => !(p.quote (i j)).good) (test.neg.congr (by simp [ix]))
  exact l.append (l.len h.space) r (r.len h.space)

end KMST.RAM
