import KMSTRAM.SweepRun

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

variable {s : ι → SweepJob} {a₀ : ι → Test.Slot} {o : ι → PrizeFlow.Labels}

namespace SweepRun
variable (h : SweepRun src x s M)
include h

theorem forward (lt : ∀ j, n j < (s j).slots.length) :
    Fast src (fun j => (s j).state (x j) (n j)) (fun j => (s j).state (x j) (n j+1)) := by
  have arg := Fast.id src (fun j => (s j).state (x j) (n j))
  obtain ⟨cur,prev⟩ := h.scales lt arg (h.room n)
  have len : Bound src n := (h.slots.len h.graph.space).mono (fun j => Nat.le_of_lt (lt j))
  have result := arg.fst.pair ((arg.snd.fst.succ len).pair (cur.changed.pair prev.changed))
  refine result.congr ?_
  intro j
  unfold SweepJob.state SweepJob.current SweepJob.old
  rw [(s j).next (lt j),(s j).next (lt j)]

theorem reverse (lt : ∀ j, n j < (s j).slots.length) :
    Fast src (fun j => .pair ((s j).state (x j) (n j)) (optional connection ((s j).result (n j+1))))
      (fun j => optional connection ((s j).result (n j))) := by
  let st j := (s j).state (x j) (n j)
  let rem j := (s j).result (n j+1)
  let env j := (st j).pair (optional connection (rem j))
  let g j := (s j).current (n j)
  let b j := (s j).old (n j)
  let q j := ((s j).slots[n j]'(lt j)).scale (s j).root (s j).now
  let test j := Test.directTest (q j) (g j)
  have space := (h.room n).extend (h.answer (fun j => n j+1))
  have arg := Fast.id src env
  obtain ⟨cur,prev⟩ := h.scales lt arg.fst space
  have found : Fast src env (fun j => optional connection (test j)) := cur.direct
  have first := found.optMap connection (fun j => Test.startConnection (b j)) (by
    let ix (m : Present test) := m.val
    have a := Fast.id (fun m : Present test => src m.val)
      (fun m => .pair (env m.val) (connection (payloadOf test m)))
    exact (prev.toGraphRun.change ix a.fst (found.present space)).startConnection a.snd)
  have next := arg.snd.optMap connection (fun j => Test.descend (q j) (g j) (b j)) (by
    let ix (m : Present rem) := m.val
    have a := Fast.id (fun m : Present rem => src m.val)
      (fun m => .pair (env m.val) (connection (payloadOf rem m)))
    have room := arg.snd.present space
    exact (cur.reindex ix a.fst room).descend (prev.toGraphRun.change ix a.fst room) a.snd)
  refine (found.isSome.branch first next).congr ?_
  intro j
  dsimp only [test,q,g,b,rem]
  rw [(s j).recurrence (lt j)]
  split
  · rename_i yes
    obtain ⟨c,eq⟩ := Option.isSome_iff_exists.mp yes
    rw [eq];rfl
  · rename_i no
    rw [Option.not_isSome_iff_eq_none.mp no]

theorem sweep : Fast src x (fun j => optional connection
    (Test.sweep (s j).root (s j).now (s j).prior (s j).slots (s j).G (s j).G)) := by
  let len j := (s j).slots.length
  let ix (m : Steps len) := m.1
  have lt (m : Steps len) : m.2.val < (s m.1).slots.length := m.2.isLt
  have sub := h.pull ix
  refine h.slots.length.recurse (h.slots.len h.graph.space) (fun j => (s j).state (x j))
    (fun j n => optional connection ((s j).result n))
    ((Fast.id _ _).pair ((Fast.const _ _ 0).pair (h.graph.data.pair h.graph.data)))
    (sub.forward lt) ?_ (sub.reverse lt)
  exact (Fast.fixed _ _ (optional connection none)).congr (by
    intro j
    simp [SweepJob.result,Test.sweep])

end SweepRun
end KMST.RAM
