import KMSTRAM.Children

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

namespace RoundRun
variable (h : RoundRun src x i st)
include h

theorem extra (data : Fast src x (fun j => offerData (o j)))
    (hit : ∀ j, PrizeFlow.select (i j) policy (st j) = some (o j)) :
    Fast src x (fun j => stateData (i j).G.n
      (PrizeFlow.applyEvent (i j) policy (st j) (.extra (o j)))) := by
  let cash j := (st j).budget.cash
  let ds j := (st j).data.deals
  let ends j := (o j).endpoints
  have cert j := (h.ready j).proposal (h.oracle j) ((select_eq (h.ready j) (h.oracle j)).symm.trans (hit j))
  have ok j := (h.ready j).ok
  have legal j := (ok j).legal (cert j).active (cert j).allowed.2.2 (cert j).price
  have both : UnionRun src x i cash ends := ⟨h.clock.bank,data.fst,fun j => (cert j).allowed.1⟩
  have bonus := (Fraction.const _ _ explicit.beta).mul (data.snd.snd.price h.space)
  have next : Bank src x i (fun j => PrizeFlow.merge (i j) (cash j) (ends j) (explicit.beta*(o j).drop)) :=
    ⟨h.toProblem,both.merge bonus⟩
  have reg j := (h.good j).budget.regular.merge (both.ok j)
    (Rat.mul_nonneg (Rat.le_of_lt PrizeFlow.beta_pos) (Rat.le_of_lt (cert j).allowed.2.2))
  have old := h.input.snd
  have bands := both.joinBands old.fst.fst
  have list := old.fst.snd
  have rows := next.update reg list (fun j => (ok j).law)
    (fun j => History.extend (PrizeFlow.operation (i j) (cash j) (ends j))
      (PrizeFlow.revise (i j) (cash j) (ends j)) explicit.beta)
    (fun j w hw => ((legal j w hw).law PrizeFlow.beta_pos beta_hi).1.push _)
    ((both.inside list).extend (Fast.id _ _).snd.fst
      (fun m => (ok m.1).aligned _ (item_mem _ m)) (fun m => legal m.1 _ (item_mem _ m)))
  have deal : Fast src x (fun j => dealData (o j)) := data.fst.pair data.snd.fst
  have deals := deal.cons old.snd.snd (old.snd.snd.len h.space)
  exact (next.money.pair h.input.fst.snd).pair ((bands.pair rows).pair (old.snd.fst.pair deals))

theorem apply {ev : ι → PrizeFlow.Event} (data : Fast src x (fun j => eventData (ev j)))
    (hit : ∀ j, PrizeFlow.event (i j) policy (st j) = some (ev j)) :
    Fast src x (fun j => stateData (i j).G.n (applyEvent (i j) policy (st j) (ev j))) := by
  refine data.byEvent ?_ ?_
  · let opts j := ordinaryOf (ev j)
    let ix (m : Present opts) := m.val
    have arg := Fast.id (fun m : Present opts => src m.val)
      (fun m => .pair (x m.val) (alarmData (payloadOf opts m)))
    have a := h.change ix arg.fst (data.fst.present h.space)
    have eq (m : Present opts) := ordinary_some (payload_eq opts m)
    have go := a.ordinary arg.snd (by
      intro m
      have hh := (hit m.val).trans (congrArg some (eq m))
      exact (PrizeFlow.selected hh).1)
    exact go.congr (by intro m;dsimp only [ix];rw [eq m])
  · let opts j := extraOf (ev j)
    let ix (m : Present opts) := m.val
    have arg := Fast.id (fun m : Present opts => src m.val)
      (fun m => .pair (x m.val) (offerData (payloadOf opts m)))
    have a := h.change ix arg.fst (data.snd.present h.space)
    have eq (m : Present opts) := extra_some (payload_eq opts m)
    have go := a.extra arg.snd (by
      intro m
      have hh := (hit m.val).trans (congrArg some (eq m))
      exact (PrizeFlow.selected hh).1)
    exact go.congr (by intro m;dsimp only [ix];rw [eq m])

def advance (i : Input) (s : PrizeFlow.State Population) :=
  match PrizeFlow.event i policy s with
  | none => s
  | some e => applyEvent i policy s e

theorem step : Fast src x (fun j => stateData (i j).G.n (advance (i j) (st j))) := by
  let opts j := PrizeFlow.event (i j) policy (st j)
  let ix (m : Present opts) := m.val
  have arg := Fast.id (fun m : Present opts => src m.val)
    (fun m => .pair (x m.val) (eventData (payloadOf opts m)))
  have a := h.change ix arg.fst (h.event.present h.space)
  exact h.event.byOption
    (fun j opt => stateData (i j).G.n (match opt with
      | none => st j
      | some e => applyEvent (i j) policy (st j) e))
    h.input (a.apply arg.snd (payload_eq opts))

end RoundRun
end KMST.RAM
