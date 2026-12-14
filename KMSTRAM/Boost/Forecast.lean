import KMSTRAM.Boost.Weighted

namespace KMST.RAM.Clock
open Growth Param Search
set_option autoImplicit false
local instance tuneForecast : Tuning := numerical

variable {ι κ α : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {t : ι → Rat} {h : ι → Growth.State} {f : ι → Funding}
  {v n : ι → Nat} {xs : ι → List α} {e : α → Data} {a : ι → Resource}
  {b : ι → Alarm} {vs : ι → List Nat}

theorem payerValid {r : Resource} {i : Input} (mem : r ∈ i.resources) (payer : ¬isEdge r) :
    getPayer r < i.G.n := by
  rw [payer_case payer] at mem
  exact List.mem_range.mp (by simpa [Input.resources] using mem : getPayer r ∈ i.vertices)

theorem live (r : Clock src x i f h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Decides src x (fun j => Growth.live (funding := f j) (i j)
      (h j).trace (h j).color (a j)) := by
  unfold Decides
  refine res.byResource ?_ ?_
  · let ix (j : Edges a) := j.val
    let ed (j : Edges a) := resourceEdge (a j.val)
    have ends (j : Edges a) := by
      have h := mem j.val
      rw [edge_case j.property] at h
      exact (i j.val).G.endpoints (ed j) (by simpa [ed,Input.resources] using h)
    have arg := Fast.id (fun j : Edges a => src j.val) (fun j => .pair (x j.val) (edge (ed j)))
    have col := arg.fst.comp (r.past.fst.pull ix)
    have sz := r.input.order.pull ix
    have left := col.labelAt sz arg.snd.fst (fun j => (ends j).1)
    have right := col.labelAt sz arg.snd.snd.fst (fun j => (ends j).2)
    refine Fast.congr (Decides.eq left right).neg ?_
    intro j
    conv => rhs;dsimp only;rw [edge_case j.property]
    simp [Growth.live,ed,ix]
  · let ix (j : Payers a) := j.val
    have arg := Fast.id (fun j : Payers a => src j.val)
      (fun j => .pair (x j.val) (.atom (getPayer (a j.val))))
    have sub := r.change ix arg.fst ((r.space.pull ix).extend (Foot.atom _ _))
    have fixed := sub.input.fixed
    have cond := (Decides.mem arg.snd fixed (fixed.len sub.space)).neg.and (sub.budgetTest arg.snd (fun j => payerValid (mem j.val) j.property))
    refine Fast.congr cond ?_
    intro j
    conv => rhs;dsimp only;rw [payer_case j.property]
    simp [Growth.live,ix]

theorem pending (r : Clock src x i f h) : Fast src x (fun j => row resource
    (Growth.pending (funding := f j) (i j) (h j))) := by
  let rs j := (i j).resources
  have list := r.input.resources
  have arg := Fast.id (fun j : Slots rs => src j.1)
    (fun j => .pair (x j.1) (resource (item rs j)))
  exact list.filter (list.len r.space) (fun j => Growth.live (funding := f j) (i j)
    (h j).trace (h j).color)
      ((r.slots list).live arg.snd (fun j => item_mem rs j))

theorem rate (r : Clock src x i f h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Fraction src x (fun j => Growth.rate (Growth.batch (funding := f j) (i j) (h j))
      ((a j).meter (i j))) := by
  let ls j := Growth.batch (funding := f j) (i j) (h j)
  let ix (m : Slots ls) := m.1
  refine r.sites.rate r.space (fun j => (a j).meter (i j)) ?_
  have arg := Fast.id (fun m : Slots ls => src m.1)
    (fun m => .pair (x m.1) (siteData (i m.1).G.n (item ls m)))
  exact (arg.fst.comp (res.pull ix)).meter (i := fun m : Slots ls => i m.1)
    (fun m => mem m.1) arg.snd (r.input.order.pull ix) (arg.fst.comp (r.input.data.snd.fst.pull ix))

theorem cap (r : Clock src x i f h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Fraction src x (fun j => Resource.cap (funding := f j) (i j) (a j)) := by
  refine Fast.price ?_ r.space
  refine res.byResource ?_ ?_
  · have arg := Fast.id (fun j : Edges a => src j.val)
      (fun j => .pair (x j.val) (edge (resourceEdge (a j.val))))
    refine arg.snd.snd.snd.congr ?_
    intro j
    conv => rhs; dsimp only; rw [edge_case j.property]
    rfl
  · let ix (j : Payers a) := j.val
    have arg := Fast.id (fun j : Payers a => src j.val)
      (fun j => .pair (x j.val) (.atom (getPayer (a j.val))))
    have sub := r.change ix arg.fst ((r.space.pull ix).extend (Foot.atom _ _))
    refine (sub.balance arg.snd (fun j => payerValid (mem j.val) j.property)).run.congr ?_
    intro j
    conv => rhs; dsimp only;rw [payer_case j.property]
    rfl

theorem gap (r : Clock src x i f h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Fraction src x (fun j => slack (funding := f j) (i j) (h j).trace (a j)) := by
  let ts j := (h j).trace
  let ix (m : Slots ts) := m.1
  have val := r.past.snd.fst.traceMass r.space (fun j => (a j).meter (i j)) (by
    have arg := Fast.id (fun m : Slots ts => src m.1)
      (fun m => .pair (x m.1) (payment (i m.1).G.n (item ts m)))
    exact (arg.fst.comp (res.pull ix)).meter (i := fun m : Slots ts => i m.1)
      (fun m => mem m.1) arg.snd.fst (r.input.order.pull ix) (arg.fst.comp (r.input.data.snd.fst.pull ix)))
  exact (r.cap res mem).sub val

end KMST.RAM.Clock
