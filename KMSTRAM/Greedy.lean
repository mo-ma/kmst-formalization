import KMSTRAM.Decisions

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Seed
set_option autoImplicit false
variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {e : ι → Edge} {es : ι → List Edge} {seen : ι → List Nat} {prev : ι → Option Edge}

theorem Fast.improve (cand : Fast src x (fun i => edge (e i)))
    (inc : Fast src x (fun i => optional edge (prev i)))
    (head : ∀ i, Bit.Small (bits (src i)) (e i).weight)
    (old : ∀ i a, prev i = Option.some a → Bit.Small (bits (src i)) a.weight) :
    Fast src x (fun i => optional edge (Seed.improve (e i) (prev i))) := by
  refine inc.isSome.casesOn ?_ ?_
  · let J := {i // (prev i).isSome}
    let ix (j : J) := j.val
    let a (j : J) := (prev j.val).get j.property
    have val := (inc.pull ix).get (fun j => j.property)
    have first := cand.pull ix
    have eq (j : J) : prev j.val = Option.some (a j) := (Option.some_get j.property).symm
    have l : Fraction (fun j : J => src j.val) (fun j => x j.val) (fun j => (e j.val).weight) :=
      ⟨first.snd.snd,Precision.of_small (Bound.input _) (fun j => head j.val)⟩
    have r : Fraction (fun j : J => src j.val) (fun j => x j.val) (fun j => (a j).weight) :=
      ⟨val.snd.snd,Precision.of_small (Bound.input _) (fun j => old j.val _ (eq j))⟩
    refine ((Decides.priceLE l r).branch (first.some (e := edge)) (val.some (e := edge))).congr ?_
    intro j
    conv => rhs;rw [eq j,Seed.improve]
    split <;> rfl
  · let ix (j : {i // ¬(prev i).isSome}) := j.val
    refine ((cand.pull ix).some (e := edge)).congr ?_
    intro j
    rw [Option.not_isSome_iff_eq_none.mp j.property]
    rfl

theorem Fast.scan (seenData : Fast src x (fun i => row Data.atom (seen i)))
    (edges : Fast src x (fun i => row edge (es i)))
    (num : Bound src (fun i => (seen i).length)) (len : Bound src (fun i => (es i).length))
    (small : ∀ i, ∀ b ∈ es i, Bit.Small (bits (src i)) b.weight) :
    Fast src x (fun i => optional edge (Seed.scan (seen i) (es i)).1) := by
  refine edges.suffix len (fun i l => optional edge (Seed.scan (seen i) l).1)
    (Fast.fixed _ _ (optional edge none)) ?_
  let ix (j : Slots es) := j.1
  let v (j : Slots es) := (Seed.scan (seen j.1) (after es j)).1
  let env (j : Slots es) := Data.pair (x j.1)
    (.pair (row edge (item es j :: after es j)) (optional edge (v j)))
  have arg := Fast.id (fun j : Slots es => src j.1) env
  have cand := arg.snd.fst.uncons.fst
  have improve := cand.improve arg.snd.snd (fun j => small _ _ (item_mem es j)) (by
    intro j a ha
    have spec := scan_spec (seen j.1) (after es j)
    unfold v at ha
    rw [ha] at spec
    exact small _ _ (after_sub es j spec.1))
  have past := arg.fst.comp (seenData.pull ix)
  have test := (Decides.mem cand.fst past (num.pull ix)).and
    (Decides.mem cand.snd.fst past (num.pull ix)).neg
  exact (test.branch improve arg.snd.snd).congr (by
    intro j
    dsimp only [ix,v,Seed.scan]
    split <;> rfl)

end KMST.RAM
