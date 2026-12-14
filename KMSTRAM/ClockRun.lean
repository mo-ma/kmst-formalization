import KMSTRAM.BankSites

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

def alarmData (z : Alarm) := Data.pair (resource z.item) (fraction z.time)

theorem earliest_eq (xs : List Alarm) : earliest xs = KMST.Test.least Alarm.time xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [earliest,ih,KMST.Test.least]
    cases KMST.Test.least Alarm.time xs with
    | none => rfl
    | some b => dsimp only;split <;> rfl

structure ClockRun (src : ι → List Nat) (x : ι → Data) (i : ι → Input) (a : ι → Budget) : Prop
    extends Problem src x i where
  book : Fast src x (fun j => bookData (i j).G.n (a j))

namespace ClockRun
variable (h : ClockRun src x i a)
include h

theorem bank : Bank src x i (fun j => (a j).cash) := ⟨h.toProblem,h.book.fst⟩

theorem slots {α : Type} {l : ι → List α} {enc : ι → α → Data}
    (list : Fast src x (fun j => row (enc j) (l j))) :
    ClockRun (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (enc m.1 (item l m)))
      (fun m => i m.1) (fun m => a m.1) :=
  ⟨h.each list,(Fast.id _ _).fst.comp (h.book.pull (fun m : Slots l => m.1))⟩

theorem external : Fast src x (fun j => row edge (PrizeFlow.external (i j) (a j))) := by
  let xs j := (i j).G.edges
  have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (edge (item xs m)))
  have sub := h.bank.slots h.data.fst.snd
  have valid (m : Slots xs) := (i m.1).G.endpoints _ (item_mem xs m)
  have left := sub.color arg.snd.fst (fun m => List.mem_range.mpr (valid m).1)
  have right := sub.color arg.snd.snd.fst (fun m => List.mem_range.mpr (valid m).2)
  refine h.data.fst.snd.dfilter h.space (fun j e => decide ((a j).cash.color e.u ≠ (a j).cash.color e.v)) ?_
  exact (Decides.eq left right).neg.congr (by simp [xs])

theorem propose (data : Fast src x (fun j => edge (e j))) (mem : ∀ j, e j ∈ (i j).G.edges) :
    Fast src x (fun j => optional alarmData (PrizeFlow.propose (i j) (a j) (e j))) := by
  let tr j := (a j).trace
  let ss j := PrizeFlow.group (i j) (a j).cash
  let ix (m : Slots tr) := m.1
  let iy (m : Slots ss) := m.1
  have valid j := (i j).G.endpoints _ (mem j)
  have pay := Fast.id (fun m : Slots tr => src m.1)
    (fun m => .pair (x m.1) (payment (i m.1).G.n (item tr m)))
  have cell := Fast.id (fun m : Slots ss => src m.1)
    (fun m => .pair (x m.1) (siteData (i m.1).G.n (item ss m)))
  have mass := h.book.snd.traceMass h.space (fun j => crosses (e j))
    (pay.snd.fst.cross (h.order.pull ix) (pay.fst.comp (data.pull ix)) (fun m => valid m.1))
  have rate := h.bank.group.rate h.space (fun j => crosses (e j))
    (cell.snd.cross (h.order.pull iy) (cell.fst.comp (data.pull iy)) (fun m => valid m.1))
  have slack := (data.snd.snd.price h.space).sub mass
  have wait := slack.div rate
  have zero := Fraction.const src x 0
  have res : Fast src x (fun j => resource (.edge (e j))) := (Fast.const _ _ 1).pair data
  have now : Fast src x (fun j => alarmData ⟨.edge (e j),0⟩) := res.pair zero.run
  have later : Fast src x (fun j => alarmData ⟨.edge (e j),Growth.slack (i j) (a j).trace (.edge (e j))
      / Growth.rate (ss j) (crosses (e j))⟩) := res.pair wait.run
  exact (Decides.priceEq slack zero).select (optional alarmData) now.some
    ((Decides.price zero rate).select (optional alarmData) later.some
      (b := fun _ => none) (Fast.fixed _ _ _))

theorem agenda : Fast src x (fun j => row alarmData (PrizeFlow.agenda (i j) (a j))) := by
  have requests := h.external.filterMap (h.external.len h.space) alarmData
    (fun j => PrizeFlow.propose (i j) (a j))
    ((h.slots h.external).propose (Fast.id _ _).snd (fun m => (List.mem_filter.mp (item_mem _ m)).1))
  let pay j := PrizeFlow.paying (i j) (a j).cash
  have arg := Fast.id (fun m : Slots pay => src m.1) (fun m => .pair (x m.1) (.atom (item pay m)))
  have amount := (h.bank.slots h.bank.paying).funds arg.snd
    (fun m => (List.mem_filter.mp (item_mem pay m)).1)
  have clocks := h.bank.paying.map (h.bank.paying.len h.space) alarmData
    (fun j => PrizeFlow.expiry (a j)) (((Fast.const _ _ 0).pair arg.snd).pair amount.run)
  exact requests.dappend clocks h.space

theorem next : Fast src x (fun j => optional alarmData (PrizeFlow.next (i j) (a j))) := by
  have got := h.agenda.least h.space (fun _ => Alarm.time) (by exact (Fast.id _ _).snd.snd)
  exact got.congr (by intro j;rw [PrizeFlow.next,earliest_eq])

end ClockRun
end KMST.RAM
