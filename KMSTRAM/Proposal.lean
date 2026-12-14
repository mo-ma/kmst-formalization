import KMSTRAM.Schedule

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM.Stage
open Growth Param Search
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {i : ι → Input} {p : ι → Form} {t : ι → Rat} {h : ι → Param.History}
  {a : ι → Resource}

abbrev times (i : Input) (p : Form) (t : Rat) (h : Param.History) :=
  Param.delay i p h (Param.active i p t h)

abbrev queue (i : Input) (p : Form) (t : Rat) (h : Param.History) :=
  Param.proposals i p h (Param.active i p t h) t

theorem delay (r : Stage src x i p t h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Fast src x (fun j => form (times (i j) (p j) (t j) (h j) (a j))) := by
  have gap := r.gap res mem
  have test := Decides.priceEq (r.rate res mem) (Fraction.const _ _ 2)
  refine (test.branch (gap.halfForm r.space) gap).congr ?_
  intro j
  unfold times Param.delay
  split <;> rfl

theorem enabled (r : Stage src x i p t h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Decides src x (fun j => Param.enabled (i j) (p j) (h j)
      (Param.active (i j) (p j) (t j) (h j)) (t j) (a j)) := by
  have zero := Fraction.const src x 0
  have tight := Decides.priceEq ((r.gap res mem).eval r.sample r.space) zero
  have pos := Decides.price zero (r.rate res mem)
  exact (tight.or pos).congr (by simp [Param.enabled])

theorem proposals (r : Stage src x i p t h) :
    Fast src x (fun j => row resource (queue (i j) (p j) (t j) (h j))) := by
  let rs j := Growth.pending (point (i j) (p j) (t j)) ((h j).eval (t j))
  have list := r.pending
  have arg := Fast.id (fun j : Slots rs => src j.1)
    (fun j => .pair (x j.1) (resource (item rs j)))
  exact list.filter (list.len r.space)
    (fun j => Param.enabled (i j) (p j) (h j) (Param.active (i j) (p j) (t j) (h j)) (t j))
    ((r.slots list).enabled arg.snd (fun j => (List.mem_filter.mp (item_mem rs j)).1))

theorem gaps (r : Stage src x i p t h) :
    Fast src x (fun j => row form (Param.gaps (i j) (p j) (h j))) := by
  let rs j := (i j).resources
  have list := r.input.resources
  have arg := Fast.id (fun j : Slots rs => src j.1)
    (fun j => .pair (x j.1) (resource (item rs j)))
  exact list.map (list.len r.space) form (fun j => Param.gap (i j) (p j) (h j))
    ((r.slots list).gap arg.snd (fun j => item_mem rs j))

theorem checks (r : Stage src x i p t h) :
    Fast src x (fun j => row form (Param.checks (i j) (p j) (t j) (h j))) := by
  let rs j := queue (i j) (p j) (t j) (h j)
  let d j := times (i j) (p j) (t j) (h j)
  let f j a := (rs j).map fun b => (d j b).minus (d j a)
  let ix (j : Slots rs) := j.1
  have list := r.proposals
  have len := list.len r.space
  have count : Bound (fun j : Slots rs => src j.1) (fun j => (f j.1 (item rs j)).length) :=
    (len.pull ix).mono (by simp [f,rs,ix])
  have all := list.flatMap len form f count (by
    let sublist (j : Slots rs) := rs j.1
    let env (j : Slots rs) := Data.pair (x j.1) (resource (item rs j))
    have arg := Fast.id (fun j : Slots rs => src j.1) env
    have sub := r.slots list
    have first := sub.delay arg.snd (fun j => proposal_mem (item_mem rs j))
    have inner := sub.proposals
    refine inner.map (len.pull ix) form (fun j b => (d j.1 b).minus (d j.1 (item rs j))) ?_
    let fst (m : Slots sublist) := m.1
    have pair := Fast.id (fun m : Slots sublist => src m.1.1)
      (fun m => .pair (env m.1) (resource (item sublist m)))
    have sub' := sub.slots inner
    have last := sub'.delay pair.snd (fun m => proposal_mem (item_mem sublist m))
    exact last.minusForm (pair.fst.comp (first.pull fst)) sub'.space)
  exact r.gaps.append (r.gaps.len r.space) all (all.len r.space)

end KMST.RAM.Stage
