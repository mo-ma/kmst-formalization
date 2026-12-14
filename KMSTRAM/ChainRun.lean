import KMSTRAM.BlockRun

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {G H : ι → Graph} {M : Nat} {us vs : ι → List Nat} {v r : ι → Nat}
  {a : ι → Tree} {es : ι → List Edge} {q : ι → KMST.Test.Scale}
  {E : ι → PrizeFlow.Set} {c : ι → PrizeFlow.Connection} {l : ι → PrizeFlow.Labels}

variable {b d : ι → Test.Block} {bs cs : ι → Test.Chain} {rs : ι → List Test.Chain}
  {w : ι → Nat}

theorem Decides.listEq {α : Type} {xs ys : ι → List α} {e : α → Data}
    (left : Fast src x (fun j => row e (xs j))) (right : Fast src x (fun j => row e (ys j)))
    (s : Space src x) (d : α)
    (cmp : ∀ {κ : Type} {r : κ → List Nat} {z : κ → Data} {a b : κ → α},
      Fast r z (fun j => e (a j)) → Fast r z (fun j => e (b j)) → Space r z →
      Decides r z (fun j => a j = b j)) :
    Decides src x (fun j => xs j = ys j) := by
  let vs j := List.range (xs j).length
  let ix (m : Slots vs) := m.1
  have list := left.length.range (left.len s)
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have l := (arg.fst.comp (left.pull ix)).getD arg.snd ((left.len s).pull ix)
    (a := fun _ => d) (Fast.fixed _ _ _)
  have r := (arg.fst.comp (right.pull ix)).getD arg.snd ((right.len s).pull ix)
    (a := fun _ => d) (Fast.fixed _ _ _)
  have all := Decides.dall list s (fun j i => (xs j).getD i d = (ys j).getD i d)
    (cmp l r (list.slots s))
  refine ((Decides.eq left.length right.length).and all).congr ?_
  intro j
  constructor
  · rintro ⟨len,h⟩
    refine List.ext_getElem len ?_
    intro i hi hj
    have hh := h i (List.mem_range.mpr hi)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      Option.getD_some] using hh
  · intro eq
    simp [eq]

theorem Decides.blockEq (left : Fast src x (fun j => blockData (b j)))
    (right : Fast src x (fun j => blockData (d j))) (s : Space src x) :
    Decides src x (fun j => b j = d j) := by
  have ids := Decides.listEq left.snd.snd right.snd.snd s 0 (fun l r _ => Decides.eq l r)
  refine ((Decides.eq left.fst right.fst).and ((Decides.eq left.snd.fst right.snd.fst).and ids)).congr ?_
  intro j
  cases b j
  cases d j
  simp

theorem Decides.chainEq (left : Fast src x (fun j => chainData (bs j)))
    (right : Fast src x (fun j => chainData (cs j))) (s : Space src x) :
    Decides src x (fun j => bs j = cs j) :=
  Decides.listEq left right s ⟨0,0,[]⟩ (fun l r => Decides.blockEq l r)

theorem Fast.key (list : Fast src x (fun j => chainData (bs j))) (s : Space src x) :
    Fast src x (fun j => chainData (Test.key (bs j))) :=
  list.take (Fast.const _ _ Test.window) (list.len s)

theorem Fast.chainIds (list : Fast src x (fun j => chainData (bs j))) (s : Space src x) :
    Fast src x (fun j => row Data.atom (Test.ids (bs j))) :=
  list.dflatMap s (fun _ => Data.atom) (fun _ => Test.Block.ids) (by exact (Fast.id _ _).snd.snd.snd)

theorem Decides.fresh (data : Fast src x (fun j => blockData (b j)))
    (list : Fast src x (fun j => chainData (bs j))) (s : Space src x) :
    Decides src x (fun j => Test.fresh (b j) (bs j)) := by
  let ids j := (b j).ids
  let ix (m : Slots ids) := m.1
  have rhs := (list.key s).chainIds s
  have arg := Fast.id (fun m : Slots ids => src m.1) (fun m => .pair (x m.1) (.atom (item ids m)))
  have test := Decides.mem arg.snd (arg.fst.comp (rhs.pull ix)) ((rhs.len s).pull ix)
  exact (Decides.dall data.snd.snd s (fun j v => v ∉ Test.ids (Test.key (bs j))) test.neg).congr
    (fun _ => Test.fresh_iff.symm)

end KMST.RAM
