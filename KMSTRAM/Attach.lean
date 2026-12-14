import KMSTRAM.Ballot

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

theorem Bank.attach (h : Bank src x i s)
    (data : Fast src x (fun j => popData (i j).G.n (pop j)))
    (edgeRun : Fast src x (fun j => edge (e j))) (mem : ∀ j, e j ∈ (i j).G.edges)
    (reg : ∀ j, Regular (i j) (s j)) (law : ∀ j, Support.Law (pop j).rows)
    (ok : ∀ j, ∀ w ∈ (pop j).rows, Aligned (i j) (s j) (pop j).bands w.item) :
    Fast src x (fun j => popData (i j).G.n (PrizeFlow.attach (i j) (s j) (pop j) (e j))) := by
  let ends j := PrizeFlow.pair (e j)
  have both : UnionRun src x i s ends := ⟨h,edgeRun.pairGroup,fun j => edge_valid (mem j)⟩
  have next : Bank src x i (fun j => PrizeFlow.merge (i j) (s j) (ends j) 0) :=
    ⟨h.toProblem,both.merge (Fraction.const _ _ 0)⟩
  have list := data.fst.snd
  have rows := next.update (fun j => (reg j).merge (both.ok j) Rat.le_refl) list law
    (fun j => PrizeFlow.cast (i j) (s j) (ends j))
    (fun j w hw => (cast_spec (ok j w hw) (both.ok j)).1)
    ((both.inside list).cast (Fast.id _ _).snd.fst (fun m => ok _ _ (item_mem _ m)))
  exact (data.fst.fst.pair rows).pair
    ((edgeRun.cons data.snd.fst (data.snd.fst.len h.space)).pair data.snd.snd)

theorem Fast.resourceTag {r : ι → Resource} (data : Fast src x (fun j => resource (r j))) :
    Decides src x (fun j => isEdge (r j)) := by
  let body (a : Resource) := match a with
    | .edge e => edge e
    | .payer v => Data.atom v
  exact (data.congr (z := fun j => .pair (flag (isEdge (r j))) (body (r j)))
    (by intro j;dsimp only;cases r j <;> simp [isEdge,body,flag,resource])).fst

theorem Fast.resourceVal {r : ι → Resource} (data : Fast src x (fun j => resource (r j)))
    (ok : ∀ j, isEdge (r j)) : Fast src x (fun j => edge (resourceEdge (r j))) :=
  (data.congr (z := fun j => .pair (.atom 1) (edge (resourceEdge (r j)))) (by
    intro j
    dsimp only
    conv => lhs;rw [edge_case (ok j)]
    rfl)).snd

theorem RoundRun.ordinary (h : RoundRun src x i st) (al : Fast src x (fun j => alarmData (z j)))
    (hit : ∀ j, PrizeFlow.next (i j) (st j).budget = some (z j)) :
    Fast src x (fun j => stateData (i j).G.n
      (PrizeFlow.applyEvent (i j) policy (st j) (.ordinary (z j)))) := by
  let item j := (z j).item
  let before j := (st j).budget.cash
  let after j := PrizeFlow.spend (before j) (z j).time
  let pop j := PrizeFlow.wait (i j) (before j) (z j).time (st j).data
  have bank := h.clock.bank
  have time := al.snd.price h.space
  have affordable j := PrizeFlow.affordable (hit j) (h.good j).cap
  have reg j := (h.good j).budget.regular
  have ok j := (h.ready j).ok.waiting (reg j) (affordable j)
  have pay := bank.spend al.snd
  have trace := bank.extend h.input.fst.snd al.snd
  have wait := bank.wait time h.input.snd (fun j w hw => ((h.ready j).ok.aligned w hw).now.sub)
  refine al.fst.resourceTag.casesOn ?_ ?_
  · let ix (m : Edges item) := m.val
    let pick (m : Edges item) := resourceEdge (item m.val)
    have eq (m : Edges item) : (z m.val).item = .edge (pick m) := edge_case m.property
    have mem (m : Edges item) := (edge_hit (hit m.val) (h.good m.val).cap (eq m)).1
    have cur : Bank (fun m : Edges item => src m.val) (fun m => x m.val)
        (fun m => i m.val) (fun m => after m.val) := ⟨h.toProblem.pull ix,pay.pull ix⟩
    have data := (al.fst.pull ix).resourceVal (fun m => m.property)
    have ends : UnionRun (fun m : Edges item => src m.val) (fun m => x m.val)
        (fun m => i m.val) (fun m => after m.val) (fun m => PrizeFlow.pair (pick m)) :=
      ⟨cur,data.pairGroup,fun m => edge_valid (mem m)⟩
    have cash := ends.merge (Fraction.const _ _ (explicit.beta*0))
    have result := cur.attach (wait.pull ix) data mem
      (fun m => (reg m.val).spend (affordable m.val))
      (fun m => (ok m.val).law) (fun m => (ok m.val).aligned)
    refine ((cash.pair (trace.pull ix)).pair result).congr ?_
    intro m
    simp only [applyEvent,policy,strategy,evolve,PrizeFlow.ordinary,act,eq m]
    rfl
  · let ix (m : Payers item) := m.val
    refine (((pay.pair trace).pair wait).pull ix).congr ?_
    intro m
    have eq : (z m.val).item = .payer (getPayer (item m.val)) := payer_case m.property
    simp only [applyEvent,policy,strategy,evolve,PrizeFlow.ordinary,act,eq]
    rfl

end KMST.RAM
