import KMSTRAM.Views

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

theorem Problem.joinBand (h : Problem src x i) (ends : Fast src x (fun j => groupData (E j)))
    (valid : ∀ j, (E j).valid (i j)) (band : Fast src x (fun j => bandData (i j).G.n (b j))) :
    Fast src x (fun j => bandData (i j).G.n ((b j).join (i j) (E j))) := by
  have sub : UnionRun src x i (fun j => (b j).part) E := ⟨⟨h,band.snd⟩,ends,valid⟩
  exact band.fst.pair (sub.merge (Fraction.const _ _ 0))

theorem Problem.frameStage (h : Problem src x i) (ends : Fast src x (fun j => groupData (E j)))
    (valid : ∀ j, (E j).valid (i j)) (data : Fast src x (fun j => frameData (i j).G.n (f j)))
    (sub : ∀ j, (f j).reps ⊆ (i j).vertices) :
    Fast src x (fun j => stageInfo ((f j).stage (E j))) := by
  have a : UnionRun src x i (fun j => (f j).band.part) E := ⟨⟨h,data.fst.snd⟩,ends,valid⟩
  exact data.fst.fst.pair ((a.touched data.snd sub).pair (a.keep data.snd sub))

namespace UnionRun
variable (h : UnionRun src x i s E)
include h

theorem views (data : Fast src x (fun j => rowData (i j).G.n (r j)))
    (ok : ∀ j, Aligned (i j) (s j) (bs j) (r j)) :
    Fast src x (fun j => row viewInfo (PrizeFlow.operation (i j) (s j) (E j) (r j)).views) := by
  let fs j := (r j).frames
  let ix (m : Slots fs) := m.1
  have arg := Fast.id (fun m : Slots fs => src m.1)
    (fun m => .pair (x m.1) (frameData (i m.1).G.n (item fs m)))
  have sub := h.inside data.fst
  have stage := sub.frameStage sub.ends sub.ok arg.snd (fun m => ((ok m.1).past _ (item_mem fs m)).sub)
  have frames := data.fst.dmap (data.fst.dlen h.space) (fun _ => stageInfo)
    (fun j => PrizeFlow.Frame.stage (E j)) stage
  exact frames.annotate h.space

theorem revise (data : Fast src x (fun j => rowData (i j).G.n (r j)))
    (ok : ∀ j, Aligned (i j) (s j) (bs j) (r j))
    (key : Fast src x (fun j => .atom (v j)))
    (legal : ∀ j, (PrizeFlow.operation (i j) (s j) (E j) (r j)).Legal)
    (valid : ∀ j, v j ∈ (PrizeFlow.operation (i j) (s j) (E j) (r j)).ids) :
    Fast src x (fun j => rowData (i j).G.n (PrizeFlow.revise (i j) (s j) (E j) (r j) (v j))) := by
  have keep := h.keep data.snd.fst (fun j => (ok j).now.sub)
  have views := h.views data ok
  refine Fast.pair ?_ ((key.cons keep (keep.len h.space)).pair data.snd.snd)
  refine data.fst.zipWith views h.space (fun j => frameData (i j).G.n)
    (fun j x y => PrizeFlow.Frame.mk (x.band.join (i j) (E j)) (y.fresh (v j))) ?_
  intro κ ix env a b prev room left right _ mem
  have sub := h.change ix prev room
  have band := sub.joinBand sub.ends sub.ok left.fst
  have reps := right.freshView room (prev.comp (key.pull ix)) (fun m =>
    (legal (ix m)).active (valid (ix m)) _ (mem m))
  exact band.pair reps

theorem joinBands (data : Fast src x (fun j => row (bandData (i j).G.n) (bs j))) :
    Fast src x (fun j => row (bandData (i j).G.n) ((bs j).map (Band.join (i j) (E j)))) := by
  have sub := h.inside data
  exact data.dmap (data.dlen h.space) (fun j => bandData (i j).G.n)
    (fun j => Band.join (i j) (E j)) (sub.joinBand sub.ends sub.ok (Fast.id _ _).snd)

end UnionRun
end KMST.RAM
