import KMSTRAM.Closure

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Metric
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {rs : ι → List Nat} {v : ι → Nat}

theorem Fast.idxOf (l : Fast src x (fun i => row Data.atom (rs i)))
    (key : Fast src x (fun i => .atom (v i))) (len : Bound src (fun i => (rs i).length)) :
    Fast src x (fun i => .atom ((rs i).idxOf (v i))) := by
  refine l.suffix len (fun i t => .atom (t.idxOf (v i))) (Fast.const _ _ 0) ?_
  let ix (j : Slots rs) := j.1
  let env (j : Slots rs) := Data.pair (x j.1) (.pair
    (row Data.atom (item rs j :: after rs j)) (.atom ((after rs j).idxOf (v j.1))))
  have arg := Fast.id (fun j : Slots rs => src j.1) env
  have step := arg.snd.snd.succ (len.after.mono (fun _ => List.idxOf_le_length))
  have test := Decides.eq arg.snd.fst.uncons.fst (arg.fst.comp (key.pull ix))
  refine (test.branch (Fast.const _ _ 0) step).congr ?_
  intro j
  dsimp only [ix]
  rw [List.idxOf_cons]
  by_cases h : item rs j = v j.1
  · simp [h]
  have ne : (item rs j == v j.1) = false := by simp [h]
  simp [h,ne]

theorem Fast.firstD (l : Fast src x (fun i => row Data.atom (rs i)))
    (len : Bound src (fun i => (rs i).length)) :
    Fast src x (fun i => .atom ((rs i).headD 0)) :=
  (l.getD (Fast.const _ _ 0) len (a := fun _ => 0) (Fast.const _ _ 0)).congr
    (by intro i;rw [List.headD_eq_getD])

theorem Fast.tail (l : Fast src x (fun i => row Data.atom (rs i))) :
    Fast src x (fun i => row Data.atom (rs i).tail) := by
  refine l.length.split ?_ ?_
  · let ix (j : {i // (rs i).length ≠ 0}) := j.val
    have view := (l.pull ix).congr (z := fun j =>
      row Data.atom ((rs (ix j)).headD 0 :: (rs (ix j)).tail)) (by
        intro j
        have ne : (rs (ix j)).length ≠ 0 := j.property
        dsimp only
        cases h : rs (ix j) with
        | nil => rw [h] at ne;contradiction
        | cons => rfl)
    exact view.uncons.snd
  refine (Fast.nil _ _ Data.atom).congr ?_
  intro j
  rw [List.eq_nil_of_length_eq_zero j.property]
  rfl

theorem Fast.codes {vs : ι → List Nat} (l : Fast src x (fun i => row Data.atom (rs i)))
    (toMap : Fast src x (fun i => row Data.atom (vs i))) (storage : Space src x) :
    Fast src x (fun i => row Data.atom ((vs i).map (code (rs i)))) := by
  refine toMap.map (toMap.len storage) Data.atom (fun i => code (rs i)) ?_
  let ix (j : Slots vs) := j.1
  have env := Fast.id (fun j : Slots vs => src j.1) (fun j => .pair (x j.1) (.atom (item vs j)))
  exact (env.fst.comp (l.pull ix)).idxOf env.snd ((l.len storage).pull ix)

end KMST.RAM
