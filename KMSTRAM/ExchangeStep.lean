import KMSTRAM.Admissible

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {a b : ι → Tree} {f g : ι → Edge} {cs : ι → List Site} {c : ι → Site}
  {m : ι → Closure.Move}

open Closure

theorem Fast.bind {α β : Type} {e : α → Data} {v : ι → Option α}
    (h : Fast src x (fun j => optional e (v j)))
    (d : β → Data) (fn : ι → α → Option β)
    (step : Fast (fun u : Present v => src u.val)
      (fun u => .pair (x u.val) (e (payloadOf v u))) (fun u => optional d (fn u.val (payloadOf v u)))) :
    Fast src x (fun j => optional d ((v j).bind (fn j))) := by
  refine h.isSome.casesOn ?_ ?_
  · let ix (u : Present v) := u.val
    have val := (h.pull ix).get (fun u => u.property)
    refine (((Fast.id _ _).pair val).comp step).congr ?_
    intro u
    conv => rhs;rw [payload_eq v u]
    rfl
  · refine (Fast.fixed _ _ (optional d none)).congr ?_
    intro u
    rw [Option.not_isSome_iff_eq_none.mp u.property]
    rfl

def moveData (m : Move) := Data.pair (tree m.source) (.pair (edge m.drop) (edge m.add))

def insertPick (F R : Tree) (H : List Site) (f : Edge) :=
  R.edges.find? (Closure.admissible (shore F f) H f)

def selectMove (R : Tree) (H : List Site) (F : Tree) :=
  (F.edges.find? (unwanted R)).bind fun f =>
    (insertPick F R H f).map (fun g => Move.mk F f g)

def advanceMove (R : Tree) (H : List Site) (F : Tree) :=
  ((selectMove R H F).map Move.dest).getD F

theorem moves_eq (R : Tree) (H : List Site) (k : Nat) (F : Tree) :
    moves R H k F = stream (selectMove R H) (advanceMove R H) k F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [moves,stream]
    simp only [advanceMove,selectMove,insertPick]
    cases F.edges.find? (unwanted R) with
    | none => rfl
    | some f =>
      dsimp only [Option.bind]
      cases R.edges.find? (admissible (shore F f) H f) with
      | none => rfl
      | some g => exact congrArg (List.cons ⟨F,f,g⟩) (ih _)

theorem Fast.insertPick (h : Fast src x (fun j => tree (a j)))
    (r : Fast src x (fun j => tree (b j))) (l : Fast src x (fun j => row (siteData (n j)) (cs j)))
    (old : Fast src x (fun j => edge (f j))) (cap : Bound src n) (s : Space src x)
    (hf : ∀ j, (f j).u < n j ∧ (f j).v < n j) (hr : ∀ j, Inside (n j) (b j)) :
    Fast src x (fun j => optional edge (RAM.insertPick (a j) (b j) (cs j) (f j))) := by
  let es j := (b j).edges
  let ix (u : Slots es) := u.1
  have arg := Fast.id (fun u : Slots es => src u.1) (fun u => .pair (x u.1) (edge (item es u)))
  refine r.snd.find (r.snd.len s) (fun j => Closure.admissible (Closure.shore (a j) (f j))
    (cs j) (f j)) ?_
  exact (arg.fst.comp (h.pull ix)).admissible (arg.fst.comp (l.pull ix)) (arg.fst.comp (old.pull ix))
    arg.snd (cap.pull ix) (r.snd.slots s) (fun u => hf u.1)
    (fun u => (hr u.1).ends _ (item_mem es u))

theorem Fast.selectMove (h : Fast src x (fun j => tree (a j)))
    (r : Fast src x (fun j => tree (b j))) (l : Fast src x (fun j => row (siteData (n j)) (cs j)))
    (cap : Bound src n) (s : Space src x) (ok : ∀ j, Inside (n j) (a j)) (hr : ∀ j, Inside (n j) (b j)) :
    Fast src x (fun j => optional moveData (RAM.selectMove (b j) (cs j) (a j))) := by
  let v j := (a j).edges.find? (Closure.unwanted (b j))
  let ix (u : Present v) := u.val
  have old := h.unwanted r s
  refine old.bind moveData (fun j f => (RAM.insertPick (a j) (b j) (cs j) f).map
    (fun g => Move.mk (a j) f g)) ?_
  have arg := Fast.id (fun u : Present v => src u.val)
    (fun u => .pair (x u.val) (edge (payloadOf v u)))
  have treeRun := arg.fst.comp (h.pull ix)
  have key := treeRun.insertPick (arg.fst.comp (r.pull ix)) (arg.fst.comp (l.pull ix))
    arg.snd (cap.pull ix) (old.present s)
    (fun u => (ok u.val).ends _ (List.mem_of_find?_eq_some (payload_eq v u))) (fun u => hr u.val)
  let w (u : Present v) := RAM.insertPick (a u.val) (b u.val) (cs u.val) (payloadOf v u)
  let jj (u : Present w) := u.val
  refine key.optMap moveData (fun u g => Move.mk (a u.val) (payloadOf v u) g) ?_
  have both := Fast.id (fun u : Present w => src u.val.val)
    (fun u => .pair (.pair (x u.val.val) (edge (payloadOf v u.val))) (edge (payloadOf w u)))
  exact (both.fst.comp (treeRun.pull jj)).pair (both.fst.snd.pair both.snd)

theorem Fast.dest (val : Fast src x (fun j => moveData (m j))) (s : Space src x) :
    Fast src x (fun j => tree (m j).dest) :=
  val.fst.replaceEdge val.snd.fst val.snd.snd s

theorem Fast.advanceMove (h : Fast src x (fun j => tree (a j)))
    (r : Fast src x (fun j => optional moveData (RAM.selectMove (b j) (cs j) (a j)))) (s : Space src x) :
    Fast src x (fun j => tree (RAM.advanceMove (b j) (cs j) (a j))) := by
  let v j := RAM.selectMove (b j) (cs j) (a j)
  have arg := Fast.id (fun u : Present v => src u.val)
    (fun u => .pair (x u.val) (moveData (payloadOf v u)))
  exact (r.optMap tree (fun _ => Move.dest) (arg.snd.dest (r.present s))).defaultVal h

end KMST.RAM
