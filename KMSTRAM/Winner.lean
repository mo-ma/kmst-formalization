import KMSTRAM.Member

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM.Stage
open Growth Param Search
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {i : ι → Input} {p : ι → Form} {t : ι → Rat} {h : ι → Param.History}
  {a : ι → Resource}

theorem winner (r : Stage src x i p t h) :
    Fast src x (fun j => optional resource (Param.winner (i j) (p j) (t j) (h j))) := by
  let rs j := queue (i j) (p j) (t j) (h j)
  let d j := times (i j) (p j) (t j) (h j)
  let prev (j : Slots rs) := Param.choose (d j.1) (t j.1) (after rs j)
  let env (j : Slots rs) := Data.pair (x j.1) (.pair (row resource (item rs j :: after rs j))
    (optional resource (prev j)))
  have list := r.proposals
  refine list.suffix (list.len r.space) (fun j l => optional resource (Param.choose (d j) (t j) l))
    (Fast.fixed _ _ (optional resource none)) ?_
  have arg := Fast.id (fun j : Slots rs => src j.1) env
  have first := arg.snd.fst.uncons.fst
  refine arg.snd.snd.isSome.casesOn ?_ ?_
  · let ix (j : Present prev) := j.val
    let raw (j : Present prev) := src j.val.1
    let base (j : Present prev) := Data.pair (x j.val.1) (resource (item rs j.val))
    let both (j : Present prev) := Data.pair (base j) (resource (payloadOf prev j))
    have eq (j : Present prev) :
        Param.choose (d j.val.1) (t j.val.1) (after rs j.val) = some (payloadOf prev j) :=
      payload_eq prev j
    have tailMem (j : Present prev) : payloadOf prev j ∈ rs j.val.1 :=
      after_sub rs j.val (choose_mem _ (eq j))
    have sub := r.slots list
    have mem : Space raw both :=
      (sub.proposals.pull ix).memberSpace (sub.space.pull ix) tailMem
    have bothArg := Fast.id raw both
    have compare := sub.change ix bothArg.fst mem
    have l := compare.delay bothArg.fst.snd (fun j => proposal_mem (item_mem rs j.val))
    have u := compare.delay bothArg.snd (fun j => proposal_mem (tailMem j))
    have test := Decides.priceLE (l.eval compare.sample mem) (u.eval compare.sample mem)
    have choice := test.branch
      (bothArg.fst.snd.some (e := resource) (a' := fun j => item rs j.val))
      (bothArg.snd.some (e := resource) (a' := payloadOf prev))
    have lower := ((arg.snd.snd.pull ix).get (fun j => j.property))
    have inp := ((arg.fst.pair first).pull ix).pair lower
    refine (inp.comp choice).congr ?_
    intro j
    conv => rhs;dsimp only;rw [Param.choose,eq j]
    dsimp only [ix,d,times]
    split <;> rfl
  · let ix (j : {j // ¬ (prev j).isSome}) := j.val
    refine ((first.pull ix).some (e := resource) (a' := fun j => item rs (ix j))).congr ?_
    intro j
    have eq : Param.choose (d j.val.1) (t j.val.1) (after rs j.val) = none :=
      Option.not_isSome_iff_eq_none.mp j.property
    dsimp only
    rw [Param.choose,eq]

end KMST.RAM.Stage
