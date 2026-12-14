import KMSTRAM.Draft

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {g : ι → Moving.Segment} {a : ι → Moving.Slot} {d : ι → Moving.Draft}
  {l : ι → List Moving.Slot} {arc : ι → Moving.Arc} {e : ι → Edge}
  {z w : ι → Rat} {b : ι → Search.Result}

open Moving (Segment Draft Slot)

namespace Roll

def times (g : Segment) (x : Rat) (d : Draft) :=
  Moving.waitLine g d (Moving.crew g x d)

def queue (g : Segment) (x : Rat) (d : Draft) :=
  Moving.proposals g d x (Moving.crew g x d)

theorem delay (r : Roll src x g t d) (key : Fast src x (fun j => slotData (a j)))
    (mem : ∀ j, a j ∈ Moving.slots (g j)) :
    Fast src x (fun j => form (times (g j) (t j) (d j) (a j))) := by
  have gap := r.slack key mem
  have test := Decides.priceEq (r.rate key mem) (.const _ _ 2)
  exact (test.select form (gap.halfForm r.space) gap).congr (by intro j;rfl)

theorem armed (r : Roll src x g t d) (key : Fast src x (fun j => slotData (a j)))
    (mem : ∀ j, a j ∈ Moving.slots (g j)) :
    Decides src x (fun j => Moving.armed (g j) (d j) (t j) (Moving.crew (g j) (t j) (d j)) (a j)) := by
  have zero := Decides.priceEq ((r.slack key mem).eval r.sample r.space) (.const _ _ 0)
  have pos := Decides.price (.const _ _ 0) (r.rate key mem)
  exact (zero.or pos).congr (by simp [Moving.armed,Moving.group])

theorem proposals (r : Roll src x g t d) :
    Fast src x (fun j => row slotData (queue (g j) (t j) (d j))) := by
  let all j := Moving.slots (g j)
  let rs j := (all j).filter (Moving.keep (g j) (d j) (t j))
  have l := r.segment.slots
  have arg := Fast.id (fun m : Slots all => src m.1)
    (fun m => .pair (x m.1) (slotData (item all m)))
  have live := l.filter (l.len r.space) (fun j => Moving.keep (g j) (d j) (t j))
    ((r.slots l).keep arg.snd (fun m => item_mem all m))
  have sub := Fast.id (fun m : Slots rs => src m.1)
    (fun m => .pair (x m.1) (slotData (item rs m)))
  exact live.filter (live.len r.space) (fun j => Moving.armed (g j) (d j) (t j)
    (Moving.crew (g j) (t j) (d j))) ((r.slots live).armed sub.snd
      (fun m => (List.mem_filter.mp (item_mem rs m)).1))

theorem gaps (r : Roll src x g t d) :
    Fast src x (fun j => row form ((Moving.slots (g j)).map (Moving.slackLine (g j) (d j)))) := by
  let all j := Moving.slots (g j)
  have l := r.segment.slots
  have arg := Fast.id (fun m : Slots all => src m.1)
    (fun m => .pair (x m.1) (slotData (item all m)))
  exact l.map (l.len r.space) form (fun j => Moving.slackLine (g j) (d j))
    ((r.slots l).slack arg.snd (fun m => item_mem all m))

theorem checks (r : Roll src x g t d) :
    Fast src x (fun j => row form (Moving.checks (g j) (d j) (t j))) := by
  let rs j := queue (g j) (t j) (d j)
  let wait j := times (g j) (t j) (d j)
  let f j a := (rs j).map fun b => (wait j b).minus (wait j a)
  let ix (j : Slots rs) := j.1
  have list := r.proposals
  have len := list.len r.space
  have count : Bound (fun j : Slots rs => src j.1) (fun j => (f j.1 (item rs j)).length) :=
    (len.pull ix).mono (by simp [f,rs,ix])
  have all := list.flatMap len form f count (by
    let sublist (j : Slots rs) := rs j.1
    let env (j : Slots rs) := Data.pair (x j.1) (slotData (item rs j))
    have arg := Fast.id (fun j : Slots rs => src j.1) env
    have sub := r.slots list
    have first := sub.delay arg.snd (fun j => Moving.proposal_mem (item_mem rs j))
    have inner := sub.proposals
    refine inner.map (len.pull ix) form (fun j b => (wait j.1 b).minus (wait j.1 (item rs j))) ?_
    let fst (m : Slots sublist) := m.1
    have pair := Fast.id (fun m : Slots sublist => src m.1.1)
      (fun m => .pair (env m.1) (slotData (item sublist m)))
    have sub' := sub.slots inner
    have last := sub'.delay pair.snd (fun m => Moving.proposal_mem (item_mem sublist m))
    exact last.minusForm (pair.fst.comp (first.pull fst)) sub'.space)
  have extra := r.gaps.append (r.gaps.len r.space) all (all.len r.space)
  exact r.base.checks.append (r.base.checks.len r.space) extra (extra.len r.space)

set_option maxHeartbeats 650000 in
theorem winner (r : Roll src x g t d) :
    Fast src x (fun j => optional slotData (Moving.winner (g j) (d j) (t j))) := by
  let rs j := queue (g j) (t j) (d j)
  let wait j := times (g j) (t j) (d j)
  let prev (j : Slots rs) := Moving.pick (wait j.1) (t j.1) (after rs j)
  let env (j : Slots rs) := Data.pair (x j.1) (.pair (row slotData (item rs j :: after rs j))
    (optional slotData (prev j)))
  have list := r.proposals
  refine list.suffix (list.len r.space) (fun j l => optional slotData (Moving.pick (wait j) (t j) l))
    (Fast.fixed _ _ (optional slotData none)) ?_
  have arg := Fast.id (fun j : Slots rs => src j.1) env
  have first := arg.snd.fst.uncons.fst
  refine arg.snd.snd.isSome.casesOn ?_ ?_
  · let ix (j : Present prev) := j.val
    let raw (j : Present prev) := src j.val.1
    let base (j : Present prev) := Data.pair (x j.val.1) (slotData (item rs j.val))
    let both (j : Present prev) := Data.pair (base j) (slotData (payloadOf prev j))
    have eq (j : Present prev) :
        Moving.pick (wait j.val.1) (t j.val.1) (after rs j.val) = some (payloadOf prev j) :=
      payload_eq prev j
    have tailMem (j : Present prev) : payloadOf prev j ∈ rs j.val.1 :=
      after_sub rs j.val (Moving.pick_mem (eq j))
    have sub := r.slots list
    have mem : Space raw both :=
      (sub.proposals.pull ix).memberSpace (sub.space.pull ix) tailMem
    have bothArg := Fast.id raw both
    have compare := sub.change ix bothArg.fst mem
    have l := compare.delay bothArg.fst.snd (fun j => Moving.proposal_mem (item_mem rs j.val))
    have u := compare.delay bothArg.snd (fun j => Moving.proposal_mem (tailMem j))
    have test := Decides.priceLE (l.eval compare.sample mem) (u.eval compare.sample mem)
    have choice := test.branch
      ((Fast.const _ _ 1).pair bothArg.fst.snd)
      ((Fast.const _ _ 1).pair bothArg.snd)
    have lower := ((arg.snd.snd.pull ix).get (fun j => j.property))
    have inp := ((arg.fst.pair first).pull ix).pair lower
    refine (inp.comp choice).congr ?_
    intro j
    conv => rhs;dsimp only;rw [Moving.pick,eq j]
    dsimp only [ix,wait,times]
    split <;> rfl
  · let ix (j : {j // ¬ (prev j).isSome}) := j.val
    refine ((first.pull ix).some (e := slotData) (a' := fun j => item rs (ix j))).congr ?_
    intro j
    have eq : Moving.pick (wait j.val.1) (t j.val.1) (after rs j.val) = none :=
      Option.not_isSome_iff_eq_none.mp j.property
    dsimp only
    rw [Moving.pick,eq]

end Roll
end KMST.RAM
