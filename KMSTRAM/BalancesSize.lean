import KMSTRAM.Journal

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

theorem Foot.balance (ord : Bound src n) (cap : Bound src k)
    (ok : ∀ j, ∀ v, Bit.Small (k j) ((s j).funds v)) :
    Foot src (fun j => cash (n j) (s j)) :=
  (Foot.labels ord (fun j => (s j).color)).pair (Foot.heights ord cap (fun j v _ => ok j v))

theorem Foot.reps (ord : Bound src (fun j => (i j).G.n))
    (team : ∀ j, Team (i j) (s j) (us j)) :
    Foot src (fun j => row Data.atom (us j)) :=
  Foot.nats (ord.mono (by
    intro j
    simpa [Input.vertices] using length_subset (team j).distinct (team j).sub))

def BandLimit (n : Nat) (b : Band) :=
  Bit.Small n b.width ∧ ∀ v, Bit.Small n (b.part.funds v)

theorem Foot.band (ord : Bound src n) (cap : Bound src k)
    (ok : ∀ j, BandLimit (k j) (b j)) :
    Foot src (fun j => bandData (n j) (b j)) :=
  (Foot.price (Precision.of_small cap (fun j => (ok j).1))).pair
    (Foot.balance ord cap (fun j => (ok j).2))

theorem Foot.rowData (ord : Bound src (fun j => (i j).G.n)) (cap : Bound src k)
    (len : Bound src (fun j => (bs j).length))
    (bands : ∀ j, ∀ b ∈ bs j, BandLimit (k j) b) (old : ∀ j, ∀ v, Bit.Small (k j) ((r j).prior v))
    (al : ∀ j, Aligned (i j) (s j) (bs j) (r j)) :
    Foot src (fun j => RAM.rowData (i j).G.n (r j)) := by
  let fs j := (r j).frames
  let ix (m : Slots fs) := m.1
  have size : Bound src (fun j => (fs j).length) := len.mono (fun j => Nat.le_of_eq (Bit.band_length (al j)))
  have prev (m : Slots fs) := (al m.1).past _ (item_mem fs m)
  have ok (m : Slots fs) : BandLimit (k m.1) (item fs m).band :=
    bands m.1 _ ((al m.1).bands ▸ List.mem_map_of_mem (item_mem fs m))
  exact (Foot.dlist size ((Foot.band (ord.pull ix) (cap.pull ix) ok).pair
    (Foot.reps (ord.pull ix) prev))).pair
    ((Foot.reps ord (fun j => (al j).now)).pair (Foot.heights ord cap (fun j v _ => old j v)))

theorem Foot.journal (size : GraphSize src (fun j => (i j).G)) (len : Bound src k)
    (ok : ∀ j, Journal (i j) (k j) (st j)) :
    Foot src (fun j => .pair (row edge (st j).data.edges) (row dealData (st j).data.deals)) := by
  let ds j := (st j).data.deals
  let ix (m : Slots ds) := m.1
  let conn (m : Slots ds) : Connection := ⟨(item ds m).endpoints,(item ds m).path⟩
  have paid (m : Slots ds) := (ok m.1).deals _ (item_mem ds m)
  obtain ⟨_,cap,small⟩ := size.prices
  have count : Bound src (fun j => (st j).data.edges.length) := len.mono (fun j => (ok j).count)
  have added : Bound src (fun j => (ds j).length) := len.mono (fun j => (ok j).added)
  exact (Foot.edges cap count (fun j _ he => small j _ (List.mem_append_left _ ((ok j).edges he)))).pair
    (Foot.list added ((size.pull ix).connectionFoot (c := conn) (fun m => (paid m).1) (fun m => (paid m).2)))

end KMST.RAM
