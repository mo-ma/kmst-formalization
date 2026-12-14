import KMSTRAM.CompressLoop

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

theorem Space.number (s : Space src (fun j => fraction (d j))) :
    Foot src (fun j => fraction (d j)) := Foot.price ((Fast.id _ _).price s).size

theorem Space.nats (s : Space src (fun j => row Data.atom (us j))) :
    Foot src (fun j => row Data.atom (us j)) := Foot.nats s.length

theorem Space.fractions {qs : ι → List Rat} (s : Space src (fun j => row fraction (qs j))) :
    Foot src (fun j => row fraction (qs j)) :=
  Foot.list s.length (((Fast.id _ _).slots s).snd.number)

theorem Space.cashFoot (h : Space src (fun j => cash (n j) (s j))) :
    Foot src (fun j => cash (n j) (s j)) :=
  h.fst.nats.pair h.snd.fractions

theorem Space.frameFoot (h : Space src (fun j => frameData (n j) (f j))) :
    Foot src (fun j => frameData (n j) (f j)) :=
  (h.fst.fst.number.pair h.fst.snd.cashFoot).pair h.snd.nats

theorem Space.rowFoot (h : Space src (fun j => rowData (n j) (r j))) :
    Foot src (fun j => rowData (n j) (r j)) :=
  (Foot.dlist ((Fast.id _ _).dlen h.fst) ((Fast.id _ _).dslots h.fst).snd.frameFoot).pair
    (h.snd.fst.nats.pair h.snd.snd.fractions)

theorem Space.taggedRows {fs : ι → List (Row → Rat)}
    (h : Space src (fun j => row (weighted (tagged (rowData (n j)) (fs j))) (rs j))) :
    Foot src (fun j => row (weighted (tagged (rowData (n j)) (fs j))) (rs j)) := by
  have each := ((Fast.id _ _).dslots h).snd
  exact Foot.dlist ((Fast.id _ _).dlen h)
    ((each.fst.fst.rowFoot.pair each.fst.snd.fractions).pair each.snd.number)

theorem Bank.taggedRow (h : Bank src x i s) (reg : ∀ j, Regular (i j) (s j))
    (data : Fast src x (fun j => rowData (i j).G.n (r j))) :
    Fast src x (fun j => tagged (rowData (i j).G.n)
      (Support.coordinates (i j).vertices (PrizeFlow.account (i j) (s j))) (r j)) := by
  let vs j := (i j).vertices
  let ix (m : Slots vs) := m.1
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have eval := (h.slots h.vertices).account (fun m => reg m.1)
    (arg.fst.comp (data.pull ix)) arg.snd (item_mem vs)
  have entries := h.vertices.map (h.vertices.len h.space) fraction
    (fun j => PrizeFlow.account (i j) (s j) (r j)) eval
  have all := Fast.cons (a := fun _ => 1) (Fast.fixed _ _ _) entries (entries.len h.space)
  refine (data.pair all).congr ?_
  intro j
  simp [tagged,col,Support.pack,Support.coordinates,List.map_map,Function.comp_def]

theorem Bank.compress (h : Bank src x i s) (reg : ∀ j, Regular (i j) (s j))
    (list : Fast src x (fun j => row (weighted (rowData (i j).G.n)) (rs j)))
    (safe : ∀ j, Support.Safe (rs j)) :
    Fast src x (fun j => row (weighted (rowData (i j).G.n))
      (Support.compress (i j).vertices (PrizeFlow.account (i j) (s j)) (rs j)).1) := by
  let fs j := Support.coordinates (i j).vertices (PrizeFlow.account (i j) (s j))
  let enc j := weighted (tagged (rowData (i j).G.n) (fs j))
  let ys j := (Support.loop (fs j) (rs j).length (rs j)).1
  have arg := Fast.id (fun m : Slots rs => src m.1)
    (fun m => .pair (x m.1) (weighted (rowData (i m.1).G.n) (item rs m)))
  have tag := (h.slots list).taggedRow (fun m => reg m.1) arg.snd.fst
  have inputs : Fast src x (fun j => row (enc j) (rs j)) :=
    (list.dmap (list.dlen h.space) enc (fun _ => id) (tag.pair arg.snd.snd)).congr (by simp)
  have size : Counter src x (fun j => (fs j).length) :=
    (h.orderRun.add (.const _ _ 1)).congr (by simp [fs,Support.coordinates,Input.vertices])
  have out := inputs.compressLoop h.space (inputs.space h.space).taggedRows size safe
  have val := Fast.id (fun m : Slots ys => src m.1)
    (fun m => .pair (x m.1) (enc m.1 (item ys m)))
  have result := out.dmap (out.dlen h.space) (fun j => weighted (rowData (i j).G.n)) (fun _ => id)
    (val.snd.fst.fst.pair val.snd.snd)
  exact result.congr (by intro j;rw [List.map_id];rfl)

end KMST.RAM
