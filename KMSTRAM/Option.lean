import KMSTRAM.Lookup

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

variable {ι α β : Type} {src : ι → List Nat} {x : ι → Data}
  {e : α → Data} {v : ι → Option α} {a : ι → α}

abbrev Present (v : ι → Option α) := {i // (v i).isSome}

def payloadOf (v : ι → Option α) (j : Present v) := (v j.val).get j.property

theorem payload_eq (v : ι → Option α) (j : Present v) :
    v j.val = some (payloadOf v j) := (Option.some_get j.property).symm

theorem Fast.optMap (h : Fast src x (fun i => optional e (v i)))
    (d : β → Data) (f : ι → α → β)
    (step : Fast (fun j : Present v => src j.val)
      (fun j => .pair (x j.val) (e (payloadOf v j))) (fun j => d (f j.val (payloadOf v j)))) :
    Fast src x (fun i => optional d ((v i).map (f i))) := by
  refine h.isSome.casesOn ?_ ?_
  · let ix (j : Present v) := j.val
    have item := (h.pull ix).get (fun j => j.property)
    have z := ((Fast.id _ _).pair item).comp step
    refine (z.some (e := d) (a' := fun j => f j.val (payloadOf v j))).congr ?_
    intro j
    conv => rhs;rw [payload_eq v j]
    rfl
  · refine (Fast.fixed _ _ (optional d none)).congr ?_
    intro j
    rw [Option.not_isSome_iff_eq_none.mp j.property]
    rfl

theorem Fast.defaultVal (h : Fast src x (fun i => optional e (v i)))
    (fallback : Fast src x (fun i => e (a i))) :
    Fast src x (fun i => e ((v i).getD (a i))) := by
  refine h.isSome.casesOn ?_ ?_
  · let ix (j : Present v) := j.val
    have item := (h.pull ix).get (fun j => j.property)
    refine item.congr ?_
    intro j
    conv => rhs;rw [payload_eq v j]
    rfl
  let ix (j : {i // ¬ (v i).isSome}) := j.val
  refine (fallback.pull ix).congr ?_
  intro j
  rw [Option.not_isSome_iff_eq_none.mp j.property]
  rfl

end KMST.RAM
