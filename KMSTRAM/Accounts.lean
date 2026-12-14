import KMSTRAM.ClockRun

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

theorem Fast.rowTime (data : Fast src x (fun j => rowData (n j) (r j))) (room : Space src x)
    (key : Fast src x (fun j => .atom (v j))) :
    Fraction src x (fun j => (r j).time (v j)) := by
  let xs j := (r j).frames
  let ix (m : Slots xs) := m.1
  have arg := Fast.id (fun m : Slots xs => src m.1)
    (fun m => .pair (x m.1) (frameData (n m.1) (item xs m)))
  have use := Decides.mem (arg.fst.comp (key.pull ix)) arg.snd.snd
    (arg.snd.snd.len (data.fst.dslots room))
  exact data.fst.dtotal room (fun j x => if v j ∈ x.reps then x.band.width else 0)
    (use.select fraction arg.snd.fst.fst (b := fun _ => 0) (Fast.fixed _ _ _))

theorem Fast.rowLabel (data : Fast src x (fun j => rowData (n j) (r j))) (room : Space src x)
    (key : Fast src x (fun j => .atom (v j))) :
    Fast src x (fun j => fraction ((r j).labels (v j))) :=
  (Decides.mem key data.snd.fst (data.snd.fst.len room)).select fraction
    (a := fun _ => 0) (Fast.fixed _ _ _) (data.rowTime room key).run

theorem Problem.labelsOf (h : Problem src x i) (data : Fast src x (fun j => rowData (i j).G.n (r j))) :
    Fast src x (fun j => heights (i j).G.n (r j).labels) := by
  let vs j := (i j).vertices
  let ix (m : Slots vs) := m.1
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  exact h.vertices.map (h.vertices.len h.space) fraction (fun j => (r j).labels)
    ((arg.fst.comp (data.pull ix)).rowLabel (h.vertices.slots h.space) arg.snd)

theorem Bank.balance (h : Bank src x i s) (reg : ∀ j, Regular (i j) (s j))
    (list : Fast src x (fun j => row Data.atom (us j)))
    (key : Fast src x (fun j => .atom (v j))) (ok : ∀ j, v j ∈ (i j).vertices) :
    Fraction src x (fun j => PrizeFlow.balance (s j) (us j) (v j)) := by
  have val := h.funds (h.color key ok) (fun j => (reg j).index _ (ok j))
  exact ((Decides.mem key list (list.len h.space)).select fraction val.run
    (b := fun _ => 0) (Fast.fixed _ _ _)).price h.space

theorem Bank.account (h : Bank src x i s) (reg : ∀ j, Regular (i j) (s j))
    (data : Fast src x (fun j => rowData (i j).G.n (r j)))
    (key : Fast src x (fun j => .atom (v j))) (ok : ∀ j, v j ∈ (i j).vertices) :
    Fast src x (fun j => fraction (PrizeFlow.account (i j) (s j) (r j) (v j))) := by
  have sum := (data.rowTime h.space key).add (h.balance reg data.snd.fst key ok)
  exact (Decides.eq key h.node).select fraction (a := fun _ => 0) (Fast.fixed _ _ _) sum.run

theorem Problem.drop (h : Problem src x i) (data : Fast src x (fun j => bandData (i j).G.n (b j)))
    (ends : Fast src x (fun j => groupData (E j))) (ok : ∀ j, (E j).valid (i j)) :
    Fraction src x (fun j => (b j).drop (i j) (E j)) := by
  have sub : UnionRun src x i (fun j => (b j).part) E := ⟨⟨h,data.snd⟩,ends,ok⟩
  have list := sub.touched sub.team (fun _ => team_valid)
  have len := list.length.cast (list.len h.space)
  have width := data.fst.price h.space
  exact (len.mul width).sub width

theorem Problem.discount (h : Problem src x i)
    (bands : Fast src x (fun j => row (bandData (i j).G.n) (bs j)))
    (ends : Fast src x (fun j => groupData (E j))) (ok : ∀ j, (E j).valid (i j)) :
    Fraction src x (fun j => D (i j) (bs j) (E j)) := by
  let ix (m : Slots bs) := m.1
  have arg := Fast.id (fun m : Slots bs => src m.1)
    (fun m => .pair (x m.1) (bandData (i m.1).G.n (item bs m)))
  exact bands.dtotal h.space (fun j => Band.drop (i j) (E j))
    ((h.each bands).drop arg.snd (arg.fst.comp (ends.pull ix)) (fun m => ok m.1)).run

end KMST.RAM
