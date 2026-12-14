import KMSTRAM.Attach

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

def stageInfo (a : History.Stage) :=
  Data.pair (fraction a.width) (.pair (row Data.atom a.inside) (row Data.atom a.outside))
def viewInfo (v : History.View) := Data.pair (stageInfo v.base) (.atom v.chosen)
def pane (w : History.Window) :=
  Data.pair (fraction w.width) (.pair (row Data.atom w.reps) (.atom w.chosen))

theorem view_length (as : List History.Stage) : (History.annotate as).length = as.length := by
  rw [← List.length_map (f := History.View.base),History.base_eq]

theorem pick_eq (a : History.Stage) (vs : List History.View) :
    History.pick a vs =
      let first := a.inside.headD 0
      let x := (vs.map History.View.chosen).getD 0 first
      if x ∈ a.inside then x else first := by
  cases vs with
  | nil => simp [History.pick,List.getD_eq_getElem?_getD]
  | cons _ _ => rfl

theorem Fast.pick (data : Fast src x (fun j => stageInfo (stg j)))
    (cap : Bound src (fun j => (stg j).inside.length))
    (list : Fast src x (fun j => row viewInfo (vs₁ j))) (len : Bound src (fun j => (vs₁ j).length)) :
    Fast src x (fun j => .atom (History.pick (stg j) (vs₁ j))) := by
  have inside := data.snd.fst
  have first := inside.firstD cap
  have vals := list.map len Data.atom (fun _ => History.View.chosen) (by exact (Fast.id _ _).snd.snd)
  have v := vals.getD (Fast.const _ _ 0) (len.mono (by simp)) first
  exact ((Decides.mem v inside cap).select Data.atom v first).congr (by intro j;rw [pick_eq])

theorem Fast.annotate (list : Fast src x (fun j => row stageInfo (as j))) (s : Space src x) :
    Fast src x (fun j => row viewInfo (History.annotate (as j))) := by
  let tail (m : Slots as) := History.annotate (after as m)
  have len := list.len s
  have size : Bound (fun m : Slots as => src m.1) (fun m => (tail m).length) :=
    len.after.mono (by simp [tail,view_length])
  have a := Fast.id (fun m : Slots as => src m.1) (fun m => .pair (x m.1) (stageInfo (item as m)))
  have cap := a.snd.snd.fst.len (list.slots s)
  have arg := Fast.id (fun m : Slots as => src m.1) (fun m => .pair (x m.1)
    (.pair (row stageInfo (item as m :: after as m)) (row viewInfo (tail m))))
  have first := arg.snd.fst.uncons.fst
  have pick := first.pick cap arg.snd.snd size
  refine list.suffix len (fun _ l => row viewInfo (History.annotate l)) (Fast.nil _ _ _) ?_
  exact Fast.cons (a := fun m => (⟨item as m,History.pick (item as m) (tail m)⟩ : History.View))
    (first.pair pick) arg.snd.snd size

theorem Fast.windows (list : Fast src x (fun j => row viewInfo (vs₁ j))) (s : Space src x) :
    Fast src x (fun j => row pane (History.windows (vs₁ j))) := by
  have arg := Fast.id (fun m : Slots vs₁ => src m.1) (fun m => .pair (x m.1) (viewInfo (item vs₁ m)))
  exact list.map (list.len s) pane (fun _ => History.View.window)
    (arg.snd.fst.fst.pair (arg.snd.fst.snd.fst.pair arg.snd.snd))

theorem Fast.freshView (data : Fast src x (fun j => viewInfo (vw j))) (s : Space src x)
    (key : Fast src x (fun j => .atom (v j)))
    (ok : ∀ j, v j ∈ (vw j).base.alive ∨ (vw j).base.hit (v j) = true) :
    Fast src x (fun j => row Data.atom ((vw j).fresh (v j))) := by
  have out := data.fst.snd.snd
  have found := Decides.mem key out (out.len s)
  have hit : Decides src x (fun j => (vw j).base.hit (v j)) := by
    refine found.neg.congr ?_
    intro j
    have := ok j
    simp [History.Stage.outside]
    grind
  exact (hit.select Data.atom key data.snd).cons out (out.len s)

end KMST.RAM
