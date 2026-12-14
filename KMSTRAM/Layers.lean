import KMSTRAM.Routes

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

namespace ScaleRun
variable (h : ScaleRun src x G q M)
include h

theorem layerFoot (num : Bound src n) (y : ι → Nat) :
    Foot src (fun j => row chainData (Test.layers (q j) (G j) (y j) (n j))) := by
  let ls j := Test.layers (q j) (G j) (y j) (n j)
  let cs (m : Slots ls) := item ls m
  have len : Bound src (fun j => (ls j).length) := by
    refine ((h.keys.len h.space).add (Bound.const _ 1)).mono ?_
    intro j
    unfold ls
    cases n j with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ k => exact Nat.le.step (List.length_filterMap_le _ _)
  have valid (m : Slots ls) := Test.layer_sound (item_mem ls m)
  refine Foot.list len ?_
  refine Foot.list (xs := cs)
    ((num.pull (fun m : Slots ls => m.1)).mono (fun m => (valid m).2)) ?_
  have small (u : Slots cs) : (item cs u).ids.length ≤ M :=
    Nat.le_trans (block_len ((valid u.1).1.valid (item_mem cs u))) (h.limit u.1.1)
  exact (Foot.atom _ _).pair ((Foot.atom _ _).pair
    (Foot.nats ((Bound.const _ M).mono small)))

theorem nextLayer (dst : Fast src x (fun j => .atom (w j)))
    (list : Fast src x (fun j => row chainData (Test.layers (q j) (G j) (w j) (n j)))) :
    Fast src x (fun j => row chainData (Test.layers (q j) (G j) (w j) (n j + 1))) := by
  have all := list.dflatMap h.space (fun _ => chainData) (fun j => Test.prepend (q j) (G j))
    (by exact (h.each list).prepend (Fast.id _ _).snd)
  refine h.reduce all ?_ dst
  intro j a mem
  obtain ⟨c,hc,m⟩ := List.mem_flatMap.mp mem
  have prev := Test.layer_sound hc
  exact (Test.prep_sound prev.1 prev.2 m).1.valid

theorem layers (dst : Fast src x (fun j => .atom (w j))) :
    Fast src x (fun j => row chainData (Test.layers (q j) (G j) (w j) (G j).n)) := by
  let num j := (G j).n
  let ix (m : Steps num) := m.1
  let state j := Test.layers (q j) (G j) (w j)
  let val (m : Steps num) := m.2.val
  have small : Bound (fun m : Steps num => src m.1) val :=
    (h.order.pull ix).mono (fun m => Nat.le_of_lt m.2.isLt)
  have room := (h.space.pull ix).extend
    ((h.reindex ix (Fast.id _ _) (h.space.pull ix)).layerFoot small (fun m => w m.1))
  have arg := Fast.id (fun m : Steps num => src m.1)
    (fun m => .pair (x m.1) (row chainData (state m.1 m.2.val)))
  refine h.count.run.iterate h.order (row chainData) state (Fast.fixed _ _ (row chainData [[]])) ?_
  exact (h.reindex ix arg.fst room).nextLayer (arg.fst.comp (dst.pull ix)) arg.snd

theorem bestRoute (start : Fast src x (fun j => .atom (v j))) (dst : Fast src x (fun j => .atom (w j))) :
    Fast src x (fun j => chainData (Test.bestRoute (q j) (G j) (v j) (w j))) :=
  (h.cheapest (h.layers dst) (fun _ _ mem => (Test.layer_sound mem).1.valid) start dst).defaultVal
    (a := fun _ => []) (Fast.nil _ _ blockData)

end ScaleRun
end KMST.RAM
