import KMSTRAM.Accounts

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

theorem Fast.dfindSome {α β : Type} {enc : ι → α → Data} {xs : ι → List α}
    (list : Fast src x (fun j => row (enc j) (xs j))) (s : Space src x) (out : β → Data)
    (fn : ι → α → Option β)
    (step : Fast (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (enc m.1 (item xs m)))
      (fun m => optional out (fn m.1 (item xs m)))) :
    Fast src x (fun j => optional out ((xs j).findSome? (fn j))) := by
  have all := list.dmap (list.dlen s) (fun _ => optional out) fn step
  have found := all.findSome s out (fun _ => _root_.id) (by exact (Fast.id _ _).snd)
  refine found.congr ?_
  intro j
  rw [← List.head?_filterMap, List.filterMap_map,List.head?_filterMap]
  rfl

abbrev oracleTest := KMST.Test.metricTest
abbrev policy := PrizeFlow.strategy oracleTest

theorem select_eq {i : Input} {t : PrizeFlow.State Population}
    (ready : Ready oracleTest i t) (oracle : Oracle oracleTest i) :
    PrizeFlow.select i policy t = proposeConnection oracleTest i t := by
  change (proposeConnection oracleTest i t).filter _ = _
  cases eq : proposeConnection oracleTest i t with
  | none => rfl
  | some o => simp [(ready.proposal oracle eq).allowed]

structure RoundRun (src : ι → List Nat) (x : ι → Data) (i : ι → Input)
    (st : ι → PrizeFlow.State Population) : Prop extends Problem src x i where
  input : Fast src x (fun j => stateData (i j).G.n (st j))
  oracle : ∀ j, Oracle oracleTest (i j)
  ready : ∀ j, Ready oracleTest (i j) (st j)
  good : ∀ j, Valid (i j) (st j)
  controls : ∃ (N D : ι → Nat), Bound src D ∧ ∀ j, ∀ w ∈ (st j).data.rows,
    Bit.Controlled (N j) (D j) (i j) w.item.prior ∧ Bit.Controlled (N j) (D j) (i j) w.item.labels

namespace RoundRun
variable (h : RoundRun src x i st)
include h

theorem change (ix : κ → ι) {arg : κ → Data}
    (prev : Fast (fun j => src (ix j)) arg (fun j => x (ix j))) (space : Space (fun j => src (ix j)) arg) :
    RoundRun (fun j => src (ix j)) arg (fun j => i (ix j)) (fun j => st (ix j)) := by
  obtain ⟨N,D,b,ok⟩ := h.controls
  exact ⟨(h.toProblem.pull ix).comp prev space,prev.comp (h.input.pull ix),
    fun j => h.oracle (ix j),fun j => h.ready (ix j),fun j => h.good (ix j),
    fun j => N (ix j),fun j => D (ix j),b.pull ix,fun j => ok (ix j)⟩

theorem clock : ClockRun src x i (fun j => (st j).budget) := ⟨h.toProblem,h.input.fst⟩

theorem find : Fast src x (fun j => optional connection
    ((st j).data.rows.findSome? (PrizeFlow.query oracleTest (i j)))) := by
  let xs j := (st j).data.rows
  let ix (m : Slots xs) := m.1
  let data (m : Slots xs) := (item xs m).item
  have list := h.input.snd.fst.snd
  have arg := Fast.id (fun m : Slots xs => src m.1)
    (fun m => .pair (x m.1) (weighted (rowData (i m.1).G.n) (item xs m)))
  have a := h.each list
  obtain ⟨N,D,b,ok⟩ := h.controls
  have ready (m : Slots xs) := (h.ready m.1).rows _ (item_mem xs m)
  have label (m : Slots xs) :=
    ((h.ready m.1).ok.aligned _ (item_mem xs m)).labeling (h.ready m.1).ok.chain
  have run : MetricRun (fun m : Slots xs => src m.1)
      (fun m => .pair (x m.1) (weighted (rowData (i m.1).G.n) (item xs m)))
      (fun m => i m.1) (fun m => (data m).prior) (fun m => (data m).labels) :=
    ⟨a,a.labelsOf arg.snd.fst,arg.snd.fst.snd.snd,fun m => (h.oracle m.1).conn,
      fun m => (label m).1,fun m => (ready m).old.1,
      fun m => KMST.Test.prior_rejected (h.oracle m.1).conn (ready m).prior,
      fun m => N m.1,fun m => D m.1,b.pull ix,fun m => ok _ _ (item_mem xs m)⟩
  exact list.dfindSome h.space connection (fun j => PrizeFlow.query oracleTest (i j)) run.test

theorem select : Fast src x (fun j => optional offerData (PrizeFlow.select (i j) policy (st j))) := by
  let hit j := (st j).data.rows.findSome? (PrizeFlow.query oracleTest (i j))
  let ix (m : Present hit) := m.val
  have arg := Fast.id (fun m : Present hit => src m.val)
    (fun m => .pair (x m.val) (connection (payloadOf hit m)))
  have sub := h.change ix arg.fst (h.find.present h.space)
  have valid (m : Present hit) : (payloadOf hit m).ends.valid (i m.val) := by
    obtain ⟨w,hw,got⟩ := List.exists_of_findSome?_eq_some (payload_eq hit m)
    have result := (h.ready m.val).result (h.oracle m.val) hw
    rw [got] at result
    exact result.valid
  have amt := sub.discount sub.input.snd.fst.fst arg.snd.fst valid
  have proposal := h.find.optMap offerData
    (fun j c => ⟨c.ends,c.path,D (i j) (st j).data.bands c.ends⟩)
    (arg.snd.fst.pair (arg.snd.snd.pair amt.run))
  exact proposal.congr (by intro j;rw [select_eq (h.ready j) (h.oracle j)];rfl)

end RoundRun
end KMST.RAM
