import KMSTRAM.ArcData

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {g : ι → Moving.Segment} {a : ι → Moving.Slot} {d : ι → Moving.Draft}
  {l : ι → List Moving.Slot} {arc : ι → Moving.Arc} {e : ι → Edge}
  {z w : ι → Rat} {b : ι → Search.Result}

open Moving (Segment Draft Slot)

structure Roll (src : ι → List Nat) (x : ι → Data) (g : ι → Segment)
    (t : ι → Rat) (d : ι → Draft) : Prop where
  segment : SegmentRun src x g
  sample : Fraction src x t
  past : Fast src x (fun j => draftData (g j).input.G.n (d j))

theorem fee_mem {a : Slot} {g : Segment} (mem : a ∈ Moving.slots g) (z : Rat) :
    a.eval z ∈ (g.atFee z).resources := by
  rw [Moving.resources]
  exact List.mem_map.mpr ⟨_,mem,rfl⟩

namespace Roll

theorem space (r : Roll src x g t d) : Space src x := r.segment.space

theorem change (r : Roll src x g t d) (ix : κ → ι) {arg : κ → Data}
    (prev : Fast (fun j => src (ix j)) arg (fun j => x (ix j))) (s : Space (fun j => src (ix j)) arg) :
    Roll (fun j => src (ix j)) arg (fun j => g (ix j)) (fun j => t (ix j)) (fun j => d (ix j)) :=
  ⟨r.segment.change ix prev s,(r.sample.pull ix).comp prev,prev.comp (r.past.pull ix)⟩

theorem slots (r : Roll src x g t d) (list : Fast src x (fun j => row slotData (l j))) :
    Roll (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (slotData (item l m)))
      (fun m => g m.1) (fun m => t m.1) (fun m => d m.1) :=
  r.change (fun m : Slots l => m.1) (Fast.id _ _).fst (list.slots r.space)

theorem base (r : Roll src x g t d) :
    Stage src x (fun j => (g j).input) (fun j => (g j).price) t (fun j => (d j).body) :=
  ⟨r.segment.input,r.segment.input.price.constantForm,r.sample,r.past.fst⟩

theorem extra (r : Roll src x g t d) :
    Stage src x (fun j => (g j).atFee 0) (fun j => (g j).price) t (fun j => (d j).body) :=
  ⟨r.segment.atFee (.const _ _ 0),r.base.price,r.sample,r.past.fst⟩

theorem keep (r : Roll src x g t d) (key : Fast src x (fun j => slotData (a j)))
    (mem : ∀ j, a j ∈ Moving.slots (g j)) :
    Decides src x (fun j => Moving.keep (g j) (d j) (t j) (a j)) := by
  have test := r.extra.live key.fst (fun j => fee_mem (mem j) 0)
  refine test.congr ?_
  intro j
  have eq : point ((g j).atFee 0) (g j).price (t j) = (g j).atFee 0 := by
    simp [point,Moving.Segment.price,Moving.Segment.atFee,Purchase.network,
      (g j).input.priceNonneg]
  rw [eq]
  cases a j <;> rfl

theorem slack (r : Roll src x g t d) (key : Fast src x (fun j => slotData (a j)))
    (mem : ∀ j, a j ∈ Moving.slots (g j)) :
    Fast src x (fun j => form (Moving.slackLine (g j) (d j) (a j))) := by
  let ts j := (d j).body.trace
  let ix (m : Slots ts) := m.1
  have val := r.base.past.snd.fst.amount r.space (fun j => (a j).meter (g j)) (by
    have arg := Fast.id (fun m : Slots ts => src m.1)
      (fun m => .pair (x m.1) (siteData (g m.1).input.G.n (item ts m).1))
    have test := (arg.fst.comp (key.fst.pull ix)).meter (i := fun m : Slots ts => (g m.1).atFee 0)
      (fun m => fee_mem (mem m.1) 0) arg.snd (r.segment.input.order.pull ix)
      (arg.fst.comp (r.segment.input.data.snd.fst.pull ix))
    exact test.congr (by intro m;dsimp only [Moving.Slot.meter,ix,ts];cases a m.1 <;> rfl))
  exact (r.segment.cap key).minusForm val r.space

theorem rate (r : Roll src x g t d) (key : Fast src x (fun j => slotData (a j)))
    (mem : ∀ j, a j ∈ Moving.slots (g j)) :
    Fraction src x (fun j => Growth.rate (Moving.group (g j) (t j) (d j)) ((a j).meter (g j))) := by
  refine (r.extra.rate key.fst (fun j => fee_mem (mem j) 0)).congr ?_
  intro j
  cases a j <;> rfl

end Roll
end KMST.RAM
