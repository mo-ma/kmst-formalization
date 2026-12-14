import KMSTRAM.Revise

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.RAM
open Growth PrizeFlow Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {s u₁ : ι → Cash} {d : ι → Rat} {us vs : ι → List Nat} {v : ι → Nat}
  {E : ι → PrizeFlow.Set} {a : ι → Budget} {b : ι → Band} {bs : ι → List Band}
  {r : ι → Row} {rs : ι → List (Support.Weight Row)} {f : ι → PrizeFlow.Frame}
  {o : ι → Offer} {es : ι → List Edge} {e : ι → Edge}
  {z : ι → Alarm} {pop : ι → Population} {st : ι → PrizeFlow.State Population}

variable {as : ι → List History.Stage} {vs₁ : ι → List History.View} {vw : ι → History.View}
  {ws : ι → List History.Window} {w : ι → History.Window} {bal : ι → Nat → Rat}
  {op : ι → History.Operation} {stg : ι → History.Stage}

theorem Fast.takeWhile {α : Type} {enc : α → Data} {xs : ι → List α}
    (list : Fast src x (fun j => row enc (xs j))) (room : Space src x)
    (pred : ι → α → Bool)
    (test : Decides (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (enc (item xs m)))
      (fun m => pred m.1 (item xs m))) :
    Fast src x (fun j => row enc ((xs j).takeWhile (pred j))) := by
  let tail (m : Slots xs) := (after xs m).takeWhile (pred m.1)
  have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1)
    (.pair (row enc (item xs m :: after xs m)) (row enc (tail m))))
  have hd := arg.snd.fst.uncons.fst
  have check := test.comp (arg.fst.pair hd)
  have len : Bound (fun m : Slots xs => src m.1) (fun m => (tail m).length) :=
    (list.len room).after.mono (fun _ => (List.takeWhile_sublist _).length_le)
  refine list.suffix (list.len room) (fun j l => row enc (l.takeWhile (pred j))) (Fast.nil _ _ _) ?_
  exact (check.select (row enc) (hd.cons arg.snd.snd len) (Fast.nil _ _ _)).congr
    (by intro m;dsimp only;rw [List.takeWhile_cons])

theorem Fast.before (list : Fast src x (fun j => row pane (ws j))) (room : Space src x)
    (key : Fast src x (fun j => .atom (v j))) :
    Fast src x (fun j => row pane (History.before (ws j) (v j))) := by
  let ix (m : Slots ws) := m.1
  have arg := Fast.id (fun m : Slots ws => src m.1) (fun m => .pair (x m.1) (pane (item ws m)))
  have test := Decides.mem (arg.fst.comp (key.pull ix)) arg.snd.snd.fst
    (arg.snd.snd.fst.len (list.slots room))
  exact list.takeWhile room (fun j w => decide (v j ∉ w.reps)) (test.neg.congr (by simp [ix]))

theorem Fast.elapsed (list : Fast src x (fun j => row pane (ws j))) (room : Space src x) :
    Fraction src x (fun j => History.elapsed (ws j)) :=
  list.total room (fun _ => History.Window.width) (by exact (Fast.id _ _).snd.fst)

theorem Fast.decrease (list : Fast src x (fun j => row pane (ws j))) (room : Space src x) :
    Fraction src x (fun j => History.decrease (ws j)) := by
  have arg := Fast.id (fun m : Slots ws => src m.1) (fun m => .pair (x m.1) (pane (item ws m)))
  have s := list.slots room
  have count := arg.snd.snd.fst.length.cast (arg.snd.snd.fst.len s)
  have width := arg.snd.fst.price s
  exact list.total room (fun _ w => (w.reps.length : Rat)*w.width-w.width)
    ((count.mul width).sub width).run

theorem Fast.windowOld (list : Fast src x (fun j => row pane (ws j))) (room : Space src x)
    (key : Fast src x (fun j => .atom (v j))) :
    Fraction src x (fun j => History.old (ws j) (v j)) := by
  let ix (m : Slots ws) := m.1
  have arg := Fast.id (fun m : Slots ws => src m.1) (fun m => .pair (x m.1) (pane (item ws m)))
  have test := Decides.mem (arg.fst.comp (key.pull ix)) arg.snd.snd.fst
    (arg.snd.snd.fst.len (list.slots room))
  exact list.total room (fun j w => if v j ∈ w.reps then w.width else 0)
    (test.select fraction arg.snd.fst (b := fun _ => 0) (Fast.fixed _ _ _))

theorem Fast.prior (list : Fast src x (fun j => row pane (ws j))) (room : Space src x)
    (key : Fast src x (fun j => .atom (v j))) (other : Fast src x (fun j => .atom (k j))) :
    Fraction src x (fun j => History.prior (ws j) (v j) (k j)) := by
  let xs j := History.before (ws j) (v j)
  let ix (m : Slots xs) := m.1
  have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (pane (item xs m)))
  have test := Decides.eq (arg.fst.comp (other.pull ix)) arg.snd.snd.snd
  exact (list.before room key).total room (fun j w => if k j = w.chosen then w.width else 0)
    (test.select fraction arg.snd.fst (b := fun _ => 0) (Fast.fixed _ _ _))

end KMST.RAM
