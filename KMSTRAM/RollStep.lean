import KMSTRAM.Rolling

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

namespace Roll

theorem fire (r : Roll src x g t d) (key : Fast src x (fun j => slotData (a j)))
    (mem : ∀ j, a j ∈ Moving.slots (g j)) :
    Fast src x (fun j => draftData (g j).input.G.n (Moving.advance (g j) (t j) (d j) (a j))) := by
  let n j := (g j).input.G.n
  let q j := times (g j) (t j) (d j) (a j)
  let ls j := Moving.crew (g j) (t j) (d j)
  let sites j := Moving.group (g j) (t j) (d j)
  have val := r.delay key mem
  have list := r.base.sites
  have more := list.dmap (list.dlen r.space) (fun j => charge (n j))
    (fun j c => (c,q j)) (by
      let ix (m : Slots sites) := m.1
      have arg := Fast.id (fun m : Slots sites => src m.1)
        (fun m => .pair (x m.1) (siteData (n m.1) (item sites m)))
      exact arg.snd.pair (arg.fst.comp (val.pull ix)))
  have trace := more.dappend r.base.past.snd.fst r.space
  have phase := r.base.past.fst.pair (r.base.active.pair val)
  have prev := r.base.past.snd.snd.snd
  have phases := Fast.dcons (e := fun j => interval (n j))
    (a := fun j => ⟨(d j).body.color,ls j,q j⟩) phase prev (prev.dlen r.space)
  have colors := r.extra.recolor key.fst (fun j => fee_mem (mem j) 0)
  have past := colors.pair (trace.pair ((r.extra.edges key.fst).pair phases))
  have first := key.snd.optList
  have taken := first.append (first.len r.space) r.past.snd (r.past.snd.len r.space)
  refine past.pair (taken.congr ?_)
  intro j
  cases a j <;> rfl

def update (g : Segment) (t : Rat) (d : Draft) :=
  match Moving.winner g d t with
  | none => d
  | some a => Moving.advance g t d a

theorem move (r : Roll src x g t d) :
    Fast src x (fun j => draftData (g j).input.G.n (update (g j) (t j) (d j))) := by
  let v j := Moving.winner (g j) (d j) (t j)
  let ix (m : Present v) := m.val
  have pick := r.winner
  refine pick.byOption (fun j o => draftData (g j).input.G.n (match o with
    | none => d j | some a => Moving.advance (g j) (t j) (d j) a)) r.past ?_
  have arg := Fast.id (fun m : Present v => src m.val)
    (fun m => .pair (x m.val) (slotData (payloadOf v m)))
  have sub := r.change ix arg.fst (pick.present r.space)
  exact sub.fire arg.snd (fun m => Moving.selected (payload_eq v m))

end Roll
end KMST.RAM
