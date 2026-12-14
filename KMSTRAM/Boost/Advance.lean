import KMSTRAM.Boost.Forecast
import KMSTRAM.ClockRun
import KMST.Boost.Prefix

namespace KMST.RAM.Clock
open Growth Param Search
set_option autoImplicit false
local instance tuneAdvance : Tuning := numerical

variable {ι κ α : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {t : ι → Rat} {h : ι → Growth.State} {f : ι → Funding}
  {v n : ι → Nat} {xs : ι → List α} {e : α → Data} {a : ι → Resource}
  {b : ι → Alarm} {vs : ι → List Nat}

theorem proposal (r : Clock src x i f h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Fast src x (fun j => optional alarmData (Growth.alarm (funding := f j)
      (i j) (h j).trace (Growth.batch (funding := f j) (i j) (h j)) (a j))) := by
  have d := r.gap res mem
  have w := r.rate res mem
  have now := Decides.priceEq d (.const _ _ 0)
  have pos := Decides.price (.const _ _ 0) w
  have first := (res.pair (Fast.fixed _ _ (fraction 0))).some (e := alarmData)
    (a' := fun j => ⟨a j,0⟩)
  have later := (res.pair (d.div w).run).some (e := alarmData)
    (a' := fun j => ⟨a j,slack (funding := f j) (i j) (h j).trace (a j) /
      Growth.rate (Growth.batch (funding := f j) (i j) (h j)) ((a j).meter (i j))⟩)
  refine (now.branch first (pos.branch later (Fast.fixed _ _ (optional alarmData none)))).congr ?_
  intro j
  unfold Growth.alarm
  split
  · rfl
  · split <;> rfl

theorem agenda (r : Clock src x i f h) :
    Fast src x (fun j => row alarmData (Growth.schedule (funding := f j) (i j) (h j))) := by
  let l j := Growth.pending (funding := f j) (i j) (h j)
  have arg := Fast.id (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (resource (item l m)))
  refine r.pending.filterMap (r.pending.len r.space) alarmData
    (fun j => Growth.alarm (funding := f j) (i j) (h j).trace
      (Growth.batch (funding := f j) (i j) (h j))) ?_
  exact (r.slots r.pending).proposal arg.snd
    (fun m => (List.mem_filter.mp (item_mem l m)).1)

theorem winner (r : Clock src x i f h) :
    Fast src x (fun j => optional alarmData (Growth.next (funding := f j) (i j) (h j))) := by
  have min := r.agenda.least r.space (fun _ => Alarm.time) (by exact (Fast.id _ _).snd.snd)
  exact min.congr (by intro j;unfold Growth.next;rw [earliest_eq])

theorem recolor (r : Clock src x i f h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Fast src x (fun j => labels (i j).G.n (Growth.recolor (h j).color (a j))) := by
  refine res.byResource ?_ ?_
  · let ix (j : Edges a) := j.val
    let ed (j : Edges a) := resourceEdge (a j.val)
    have ends (j : Edges a) := by
      have q := mem j.val
      rw [edge_case j.property] at q
      exact (i j.val).G.endpoints (ed j) (by simpa [ed,Input.resources] using q)
    have arg := Fast.id (fun j : Edges a => src j.val) (fun j => .pair (x j.val) (edge (ed j)))
    have col := arg.fst.comp (r.past.fst.pull ix)
    have sz := r.input.order.pull ix
    have left := col.labelAt sz arg.snd.fst (fun j => (ends j).1)
    have right := col.labelAt sz arg.snd.snd.fst (fun j => (ends j).2)
    let vs (j : Edges a) := (i j.val).vertices
    let env (j : Edges a) := Data.pair (x j.val) (edge (ed j))
    have list := arg.fst.comp (r.input.vertices.pull ix)
    have len := (r.input.vertices.len r.space).pull ix
    have change := list.map len Data.atom
      (fun j => Growth.recolor (h j.val).color (.edge (ed j))) (by
        let fst (l : Slots vs) := l.1
        have cur := Fast.id (fun l : Slots vs => src l.1.val)
          (fun l => .pair (env l.1) (.atom (item vs l)))
        have c := (cur.fst.comp (col.pull fst)).labelAt (sz.pull fst)
          cur.snd (fun l => List.mem_range.mp (item_mem vs l))
        have test := Decides.eq c (cur.fst.comp (right.pull fst))
        refine (test.branch (cur.fst.comp (left.pull fst)) c).congr ?_
        intro l
        dsimp only [ix,fst,vs,Growth.recolor]
        split <;> rfl)
    refine change.congr ?_
    intro j
    conv => rhs;dsimp only;rw [edge_case j.property]
    rfl
  · let ix (j : Payers a) := j.val
    have arg := Fast.id (fun j : Payers a => src j.val)
      (fun j => .pair (x j.val) (.atom (getPayer (a j.val))))
    refine (arg.fst.comp (r.past.fst.pull ix)).congr ?_
    intro j
    rw [payer_case j.property]
    rfl

def recorded (a : Resource) (es : List Edge) : List Edge :=
  match a with
  | .edge e => e :: es
  | .payer _ => es

theorem edges (r : Clock src x i f h) (res : Fast src x (fun j => resource (a j))) :
    Fast src x (fun j => row edge (recorded (a j) (h j).recorded)) := by
  have prev := r.past.snd.snd.fst
  refine res.byResource ?_ ?_
  · let ix (j : Edges a) := j.val
    have arg := Fast.id (fun j : Edges a => src j.val)
      (fun j => .pair (x j.val) (edge (resourceEdge (a j.val))))
    have push := Fast.cons (a := fun j : Edges a => resourceEdge (a j.val)) arg.snd
      (arg.fst.comp (prev.pull ix)) ((prev.len r.space).pull ix)
    refine push.congr ?_
    intro j
    conv => rhs;dsimp only;rw [edge_case j.property]
    rfl
  let ix (j : Payers a) := j.val
  have arg := Fast.id (fun j : Payers a => src j.val)
    (fun j => .pair (x j.val) (.atom (getPayer (a j.val))))
  refine (arg.fst.comp (prev.pull ix)).congr ?_
  intro j
  rw [payer_case j.property]
  rfl

theorem fire (r : Clock src x i f h) (al : Fast src x (fun j => alarmData (b j)))
    (hit : ∀ j, Growth.next (funding := f j) (i j) (h j) = some (b j)) :
    Fast src x (fun j => ledger (i j).G.n (Growth.step (funding := f j) (i j) (h j) (b j))) := by
  have mem (j : ι) : (b j).item ∈ (i j).resources := by
    obtain ⟨u,hu,eq⟩ := List.mem_filterMap.mp (earliest_le (hit j)).1
    have ok := (List.mem_filter.mp hu).1
    unfold Growth.alarm at eq
    split at eq
    · rw [← Option.some.inj eq];exact ok
    · split at eq
      · rw [← Option.some.inj eq];exact ok
      · contradiction
  have color := r.recolor al.fst mem
  have recs := r.edges al.fst
  have old := r.past.snd.snd.snd
  have phaseRun := Fast.dcons (e := fun j => phase (i j).G.n)
    (a := fun j => current (funding := f j) (i j) (h j) (b j))
    (r.past.fst.pair (r.active.pair al.snd)) old (old.dlen r.space)
  let ls j := Growth.batch (funding := f j) (i j) (h j)
  have arg := Fast.id (fun m : Slots ls => src m.1)
    (fun m => .pair (x m.1) (siteData (i m.1).G.n (item ls m)))
  have now := r.sites.dmap (r.sites.dlen r.space) (fun j => payment (i j).G.n)
    (fun j c => (c,(b j).time))
    (arg.snd.pair (arg.fst.comp (al.snd.pull (fun m : Slots ls => m.1))))
  have trace := now.dappend r.past.snd.fst r.space
  exact color.pair (trace.pair (recs.pair phaseRun))

theorem advance (r : Clock src x i f h) :
    Fast src x (fun j => ledger (i j).G.n (Boost.Predicted.tick (f := f j) (i j) (h j))) := by
  let opt j := Growth.next (funding := f j) (i j) (h j)
  let ix (m : Present opt) := m.val
  refine r.winner.byOption (fun j o => ledger (i j).G.n (match o with
    | none => h j
    | some ev => Growth.step (funding := f j) (i j) (h j) ev)) r.past ?_
  have arg := Fast.id (fun m : Present opt => src m.val)
    (fun m => .pair (x m.val) (alarmData (payloadOf opt m)))
  exact (r.change ix arg.fst (r.winner.present r.space)).fire arg.snd (payload_eq opt)

end KMST.RAM.Clock
