import KMSTRAM.Replay

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM.Stage
open Growth Param Search
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {i : ι → Input} {p : ι → Form} {t : ι → Rat} {h : ι → Param.History}
  {a : ι → Resource}

theorem live (r : Stage src x i p t h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Decides src x (fun j => Growth.live (point (i j) (p j) (t j))
      ((h j).eval (t j)).trace (h j).color (a j)) := by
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
    have cond := (Decides.mem arg.snd fixed (fixed.len sub.space)).neg.and (sub.budgetTest arg.snd)
    refine Fast.congr cond ?_
    intro j
    conv => rhs;dsimp only;rw [payer_case j.property]
    simp [Growth.live,ix]
    rfl

theorem pending (r : Stage src x i p t h) : Fast src x (fun j => row resource
    (Growth.pending (point (i j) (p j) (t j)) ((h j).eval (t j)))) := by
  let rs j := (i j).resources
  have list := r.input.resources
  have arg := Fast.id (fun j : Slots rs => src j.1)
    (fun j => .pair (x j.1) (resource (item rs j)))
  exact list.filter (list.len r.space) (fun j => Growth.live (point (i j) (p j) (t j))
    ((h j).eval (t j)).trace (h j).color)
      ((r.slots list).live arg.snd (fun j => item_mem rs j))

theorem gap (r : Stage src x i p t h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Fast src x (fun j => form (Param.gap (i j) (p j) (h j) (a j))) := by
  let ts j := (h j).trace
  let ix (m : Slots ts) := m.1
  have val := r.past.snd.fst.amount r.space (fun j => (a j).meter (i j)) (by
    have arg := Fast.id (fun m : Slots ts => src m.1)
      (fun m => .pair (x m.1) (siteData (i m.1).G.n (item ts m).1))
    exact (arg.fst.comp (res.pull ix)).meter (i := fun m : Slots ts => i m.1)
      (fun m => mem m.1) arg.snd (r.input.order.pull ix) (arg.fst.comp (r.input.data.snd.fst.pull ix)))
  exact (res.resourceCap r.price).minusForm val r.space

theorem rate (r : Stage src x i p t h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Fraction src x (fun j => Growth.rate (Param.sites (h j) (Param.active (i j) (p j) (t j) (h j)))
      ((a j).meter (i j))) := by
  let ls j := Param.sites (h j) (Param.active (i j) (p j) (t j) (h j))
  let ix (m : Slots ls) := m.1
  refine r.sites.rate r.space (fun j => (a j).meter (i j)) ?_
  have arg := Fast.id (fun m : Slots ls => src m.1)
    (fun m => .pair (x m.1) (siteData (i m.1).G.n (item ls m)))
  exact (arg.fst.comp (res.pull ix)).meter (i := fun m : Slots ls => i m.1)
    (fun m => mem m.1) arg.snd (r.input.order.pull ix) (arg.fst.comp (r.input.data.snd.fst.pull ix))

end KMST.RAM.Stage
