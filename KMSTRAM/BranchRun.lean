import KMSTRAM.StoredRows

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

theorem Fast.scaleRows (list : Fast src x (fun j => row (weighted (rowData (n j))) (rs j)))
    (mass : Fraction src x d) (space : Space src x) :
    Fast src x (fun j => row (weighted (rowData (n j))) ((rs j).map (Support.scale (d j)))) := by
  let ix (m : Slots rs) := m.1
  have arg := Fast.id (fun m : Slots rs => src m.1)
    (fun m => .pair (x m.1) (weighted (rowData (n m.1)) (item rs m)))
  have val := ((mass.pull ix).comp arg.fst).mul (arg.snd.snd.price (list.dslots space))
  exact list.dmap (list.dlen space) (fun j => weighted (rowData (n j)))
    (fun j => Support.scale (d j)) (arg.snd.fst.pair val.run)

theorem Bank.update (h : Bank src x i s) (reg : ∀ j, Regular (i j) (s j))
    (list : Fast src x (fun j => row (weighted (rowData (i j).G.n)) (rs j)))
    (law : ∀ j, Support.Law (rs j)) (next : ι → Row → List (Support.Weight Row))
    (laws : ∀ j, ∀ w ∈ rs j, Support.Law (next j w.item))
    (step : Fast (fun m : Slots rs => src m.1)
      (fun m => .pair (x m.1) (weighted (rowData (i m.1).G.n) (item rs m)))
      (fun m => row (weighted (rowData (i m.1).G.n)) (next m.1 (item rs m).item))) :
    Fast src x (fun j => row (weighted (rowData (i j).G.n))
      (Support.update (i j).vertices (PrizeFlow.account (i j) (s j)) (next j) (rs j))) := by
  have arg := Fast.id (fun m : Slots rs => src m.1)
    (fun m => .pair (x m.1) (weighted (rowData (i m.1).G.n) (item rs m)))
  have room := list.dslots h.space
  have rows := list.dflatMap h.space (fun j => weighted (rowData (i j).G.n))
    (fun j w => (next j w.item).map (Support.scale w.mass))
    (step.scaleRows (arg.snd.snd.price room) room)
  exact h.compress reg rows (fun j => (Support.branch_law (law j) (laws j)).1)

theorem Fast.pushRow {α : Type} {enc : α → Data} {xs : ι → List (Support.Weight α)}
    (list : Fast src x (fun j => row (weighted enc) (xs j))) (s : Space src x)
    (order : ι → Nat) (fn : ι → α → Row)
    (step : Fast (fun m : Slots xs => src m.1)
      (fun m => .pair (x m.1) (weighted enc (item xs m)))
      (fun m => rowData (order m.1) (fn m.1 (item xs m).item))) :
    Fast src x (fun j => row (weighted (rowData (order j))) (Support.push (fn j) (xs j))) :=
  list.dmap (list.dlen s) (fun j => weighted (rowData (order j)))
    (fun j => Support.Weight.map (fn j)) (step.pair (Fast.id _ _).snd.snd)

theorem Fast.pairGroup (data : Fast src x (fun j => edge (e j))) :
    Fast src x (fun j => groupData (PrizeFlow.pair (e j))) :=
  data.fst.pair data.snd.fst.one

theorem edge_valid {i : Input} {e : Edge} (he : e ∈ i.G.edges) :
    (PrizeFlow.pair e).valid i :=
  List.cons_subset.mpr ⟨List.mem_range.mpr (i.G.endpoints _ he).1,
    (by intro v hv;rw [show v = e.v from List.mem_singleton.mp hv];exact List.mem_range.mpr (i.G.endpoints _ he).2)⟩

end KMST.RAM
