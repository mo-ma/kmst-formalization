import KMSTRAM.Stops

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

theorem keys : Fast src x (fun j => row chainData (Test.keys (q j) (G j))) :=
  h.blocks.enumerate (h.blocks.len h.space) (h.count.min (Counter.const _ _ Test.window))
    (M := Test.window) (fun _ => Nat.min_le_right _ _)

theorem prepend (list : Fast src x (fun j => chainData (bs j))) :
    Fast src x (fun j => row chainData (Test.prepend (q j) (G j) (bs j))) := by
  let blocks j := Test.blocks (q j) (G j)
  let filt j := (blocks j).filter (fun a => Test.fresh a (bs j))
  let ix (m : Slots blocks) := m.1
  have arg := Fast.id (fun m : Slots blocks => src m.1) (fun m => .pair (x m.1) (blockData (item blocks m)))
  have stage : Fast src x (fun j => row blockData (filt j)) :=
    h.blocks.dfilter h.space (fun j a => Test.fresh a (bs j))
      (Decides.fresh arg.snd (arg.fst.comp (list.pull ix)) (h.blocks.slots h.space))
  let ix' (m : Slots filt) := m.1
  have arg' := Fast.id (fun m : Slots filt => src m.1) (fun m => .pair (x m.1) (blockData (item filt m)))
  have added := stage.map (stage.len h.space) chainData (fun j a => a :: bs j)
    (arg'.snd.cons (arg'.fst.comp (list.pull ix')) ((list.len h.space).pull ix'))
  exact list.cons added (added.len h.space)

theorem matchKey (routes : Fast src x (fun j => row chainData (rs j)))
    (key : Fast src x (fun j => chainData (cs j))) :
    Fast src x (fun j => row chainData ((rs j).filter (fun bs => decide (Test.key bs = cs j)))) := by
  let ix (m : Slots rs) := m.1
  have arg := Fast.id (fun m : Slots rs => src m.1) (fun m => .pair (x m.1) (chainData (item rs m)))
  have s := routes.slots h.space
  refine routes.dfilter h.space (fun j bs => decide (Test.key bs = cs j)) ?_
  exact (Decides.chainEq (arg.snd.key s) (arg.fst.comp (key.pull ix)) s).congr (by simp [ix])

theorem cheapest (routes : Fast src x (fun j => row chainData (rs j)))
    (valid : ∀ j, ∀ a ∈ rs j, a ⊆ Test.blocks (q j) (G j))
    (start : Fast src x (fun j => .atom (v j))) (dst : Fast src x (fun j => .atom (w j))) :
    Fast src x (fun j => optional chainData
      (Test.least (fun a => Test.fare (q j) (G j) (w j) a (v j)) (rs j))) := by
  let ix (m : Slots rs) := m.1
  have arg := Fast.id (fun m : Slots rs => src m.1) (fun m => .pair (x m.1) (chainData (item rs m)))
  exact routes.least h.space (fun j a => Test.fare (q j) (G j) (w j) a (v j))
    ((h.each routes).fare arg.snd (fun m => valid m.1 _ (item_mem rs m))
      (arg.fst.comp (start.pull ix)) (arg.fst.comp (dst.pull ix))).run

theorem reduce (routes : Fast src x (fun j => row chainData (rs j)))
    (valid : ∀ j, ∀ a ∈ rs j, a ⊆ Test.blocks (q j) (G j)) (dst : Fast src x (fun j => .atom (w j))) :
    Fast src x (fun j => row chainData (Test.reduce (q j) (G j) (w j) (rs j))) := by
  let ks j := Test.keys (q j) (G j)
  let ix (m : Slots ks) := m.1
  have arg := Fast.id (fun m : Slots ks => src m.1) (fun m => .pair (x m.1) (chainData (item ks m)))
  have a := h.each h.keys
  have filt := a.matchKey (arg.fst.comp (routes.pull ix)) arg.snd
  refine h.keys.filterMap (h.keys.len h.space) chainData
    (fun j k => Test.least (fun b => Test.fare (q j) (G j) (w j) b 0)
      ((rs j).filter (fun b => decide (Test.key b = k)))) ?_
  exact a.cheapest filt (fun m a mem => valid m.1 a (List.mem_filter.mp mem).1)
    (Fast.const _ _ 0) (arg.fst.comp (dst.pull ix))

end ScaleRun

end KMST.RAM
