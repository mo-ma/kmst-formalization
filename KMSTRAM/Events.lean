import KMSTRAM.Offers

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

def ordinaryOf : PrizeFlow.Event → Option Alarm
  | .ordinary z => some z
  | .extra _ => none
def extraOf : PrizeFlow.Event → Option Offer
  | .ordinary _ => none
  | .extra o => some o
def eventData (e : PrizeFlow.Event) :=
  Data.pair (optional alarmData (ordinaryOf e)) (optional offerData (extraOf e))

theorem Fast.instant {opt : ι → Option Alarm}
    (h : Fast src x (fun j => optional alarmData (opt j))) (room : Space src x) :
    Decides src x (fun j => PrizeFlow.instant (opt j)) := by
  let env (m : Present opt) := Data.pair (x m.val) (alarmData (payloadOf opt m))
  have arg := Fast.id (fun m : Present opt => src m.val) env
  have active := Decides.priceEq (arg.snd.snd.price (h.present room)) (Fraction.const _ _ 0)
  exact h.byOption (fun _ a => flag (PrizeFlow.instant a)) (Fast.fixed _ _ _)
    (active.congr (by simp [PrizeFlow.instant]))

theorem RoundRun.event (h : RoundRun src x i st) :
    Fast src x (fun j => optional eventData (PrizeFlow.event (i j) policy (st j))) := by
  let opts j := PrizeFlow.next (i j) (st j).budget
  let offers j := PrizeFlow.select (i j) policy (st j)
  have alarm := h.clock.next
  have reg := alarm.optMap eventData (fun _ => PrizeFlow.Event.ordinary) (by
    have arg := Fast.id (fun m : Present opts => src m.val)
      (fun m => .pair (x m.val) (alarmData (payloadOf opts m)))
    exact arg.snd.some.pair (Fast.fixed _ _ (optional offerData none)))
  have alt := h.select.byOption (fun j val => optional eventData (match val with
    | none => (opts j).map PrizeFlow.Event.ordinary
    | some o => some (PrizeFlow.Event.extra o))) reg (by
      have arg := Fast.id (fun m : Present offers => src m.val)
        (fun m => .pair (x m.val) (offerData (payloadOf offers m)))
      exact Fast.some (e := eventData) (a' := fun m => PrizeFlow.Event.extra (payloadOf offers m))
        ((Fast.fixed _ _ (optional alarmData none)).pair arg.snd.some))
  refine ((alarm.instant h.space).branch reg alt).congr ?_
  intro j
  simp only [PrizeFlow.event,opts]
  split <;> rfl

theorem ordinary_some {ev : PrizeFlow.Event} {z : Alarm} (h : ordinaryOf ev = some z) :
    ev = .ordinary z := by cases ev <;> simp_all [ordinaryOf]

theorem extra_some {ev : PrizeFlow.Event} {o : Offer} (h : extraOf ev = some o) :
    ev = .extra o := by cases ev <;> simp_all [extraOf]

theorem Fast.byEvent {ev : ι → PrizeFlow.Event}
    (data : Fast src x (fun j => eventData (ev j)))
    (reg : Fast (fun m : Present (fun j => ordinaryOf (ev j)) => src m.val)
      (fun m => .pair (x m.val) (alarmData (payloadOf (fun j => ordinaryOf (ev j)) m)))
      (fun m => y m.val))
    (purchase : Fast (fun m : Present (fun j => extraOf (ev j)) => src m.val)
      (fun m => .pair (x m.val) (offerData (payloadOf (fun j => extraOf (ev j)) m)))
      (fun m => y m.val)) : Fast src x y := by
  let a j := ordinaryOf (ev j)
  let b j := extraOf (ev j)
  refine data.fst.isSome.casesOn ?_ ?_
  · let ix (m : Present a) := m.val
    exact ((Fast.id _ _).pair ((data.fst.pull ix).get (fun m => m.property))).comp reg
  · let Other := {j // ¬ (a j).isSome}
    let ix (m : Other) := m.val
    have hit (m : Other) : (b m.val).isSome := by
      have miss := m.property
      unfold a at miss
      unfold b
      cases eq : ev m.val <;> simp [eq,ordinaryOf,extraOf] at miss ⊢
    let ix' (m : Other) : Present b := ⟨m.val,hit m⟩
    exact ((Fast.id _ _).pair ((data.snd.pull ix).get hit)).comp (purchase.pull ix')

end KMST.RAM
