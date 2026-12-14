import KMSTRAM.Enumerate

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {α β : Type} {xs : ι → List α} {e : α → Data} {v : ι → α} {M : Nat}

theorem Fast.atMember {arg : κ → Data} {r : κ → α} (idx : κ → ι)
    (mem : ∀ j, r j ∈ xs (idx j)) (fn : ι → α → Data)
    (each : Fast (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (e (item xs m)))
      (fun m => fn m.1 (item xs m)))
    (env : Fast (fun j => src (idx j)) arg (fun j => .pair (x (idx j)) (e (r j)))) :
    Fast (fun j => src (idx j)) arg (fun j => fn (idx j) (r j)) := by
  have loc (j : κ) : ∃ k : Fin (xs (idx j)).length, (xs (idx j))[k.val] = r j := by
    obtain ⟨k,hk,eq⟩ := List.getElem_of_mem (mem j)
    exact ⟨⟨k,hk⟩,eq⟩
  let ix (j : κ) : Slots xs := ⟨idx j,Classical.choose (loc j)⟩
  have eq (j : κ) : item xs (ix j) = r j := Classical.choose_spec (loc j)
  have val := env.congr (z := fun j => .pair (x (idx j)) (e (item xs (ix j)))) (by simp [eq])
  exact (val.comp (each.pull ix)).congr (fun j => congrArg (fn (idx j)) (eq j))

theorem Fast.least (h : Fast src x (fun j => row e (xs j))) (s : Space src x)
    (price : ι → α → Rat)
    (cost : Fast (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (e (item xs m)))
      (fun m => fraction (price m.1 (item xs m)))) :
    Fast src x (fun j => optional e (Test.least (price j) (xs j))) := by
  let ix (m : Slots xs) := m.1
  let prev (m : Slots xs) := Test.least (price m.1) (after xs m)
  let env (m : Slots xs) := Data.pair (x m.1) (.pair (row e (item xs m :: after xs m))
    (optional e (prev m)))
  have arg := Fast.id (fun m : Slots xs => src m.1) env
  have first := arg.snd.fst.uncons.fst
  refine h.suffix (h.len s) (fun j us => optional e (Test.least (price j) us))
    (Fast.fixed _ _ (optional e none)) ?_
  refine arg.snd.snd.isSome.casesOn ?_ ?_
  · let jj (u : Present prev) := u.val
    let index (u : Present prev) := u.val.1
    let raw (u : Present prev) := src u.val.1
    let base (u : Present prev) := Data.pair (x u.val.1) (e (item xs u.val))
    let both (u : Present prev) := Data.pair (base u) (e (payloadOf prev u))
    have tailMem (u : Present prev) : payloadOf prev u ∈ xs u.val.1 :=
      after_sub xs u.val (Test.least_some (payload_eq prev u)).1
    have sub := Fast.id (fun m : Slots xs => src m.1)
      (fun m => .pair (x m.1) (e (item xs m)))
    have mem : Space raw both := ((sub.fst.comp (h.pull ix)).pull jj).memberSpace
      ((h.slots s).pull jj) tailMem
    have pair := Fast.id raw both
    have left := (pair.fst.comp (cost.pull jj)).price mem
    have right := (Fast.atMember index tailMem (fun j a => fraction (price j a)) cost
      (pair.fst.fst.pair pair.snd)).price mem
    have choice := (Decides.priceLE left right).select e pair.fst.snd pair.snd
    have lower := (arg.snd.snd.pull jj).get (fun j => j.property)
    have inp := ((arg.fst.pair first).pull jj).pair lower
    refine ((Fast.const _ _ 1).pair (inp.comp choice)).congr ?_
    intro u
    have eq := payload_eq prev u
    unfold prev at eq
    conv => rhs;dsimp only;rw [Test.least,eq]
    rfl
  · let jj (m : {j // ¬ (prev j).isSome}) := m.val
    refine ((Fast.const _ _ 1).pair (first.pull jj)).congr ?_
    intro u
    have eq := Option.not_isSome_iff_eq_none.mp u.property
    unfold prev at eq
    dsimp only
    rw [Test.least,eq]
    rfl

end KMST.RAM
