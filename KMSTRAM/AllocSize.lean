import KMSTRAM.Amounts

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
variable {ys : ι → List Reassignment.Row} {ar : ι → Reassignment.Row} {m : ι → Nat}

def demandList (n : Nat) (x : Reassignment.Row) := x.cap :: x.duration :: (List.range n).map x.use

theorem Fast.demandList (h : Fast src x (fun j => demand (n j) (ar j))) (s : Space src x) :
    Fast src x (fun j => row fraction (RAM.demandList (n j) (ar j))) := by
  have tail := h.snd.snd.fst.cons h.snd.snd.snd (h.snd.snd.snd.len s)
  exact h.snd.fst.cons tail (tail.len s)

theorem Fast.allocLimits (list : Fast src x (fun j => row (demand (n j)) (ys j)))
    (s : Space src x) (ok : ∀ j, ∀ a ∈ ys j, a.id < n j) :
    ∃ m b : ι → Nat, Bound src m ∧ ∀ j, 0 < b j ∧ b j ≤ 2^(m j) ∧
      ∀ a ∈ ys j, Amount.Valid (n j) (b j) (m j) a := by
  let all j := (ys j).flatMap (RAM.demandList (n j))
  have vals : Fast src x (fun j => row fraction (all j)) :=
    list.dflatMap s (fun _ => fraction) (fun j => RAM.demandList (n j))
      (by exact (Fast.id _ _).snd.demandList (list.dslots s))
  refine ⟨_,fun j => Param.common (all j),(vals.digits s).bound,?_⟩
  intro j
  obtain ⟨pos,cap,each⟩ := Param.common_size (all j)
  refine ⟨pos,cap,?_⟩
  intro a ha
  have fit (v : Rat) (hv : v ∈ RAM.demandList (n j) a) := each v (List.mem_flatMap.mpr ⟨_,ha,hv⟩)
  exact ⟨ok j a ha,fit _ List.mem_cons_self,fit _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun v hv => fit _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_range.mpr hv))))⟩

theorem Foot.heights (ord : Bound src n) (cap : Bound src m)
    (ok : ∀ j, ∀ v < n j, Bit.Small (m j) (bal j v)) :
    Foot src (fun j => RAM.heights (n j) (bal j)) := by
  let xs j := (List.range (n j)).map (bal j)
  let ix (m : Slots xs) := m.1
  refine Foot.list (xs := xs) (ord.mono (by simp [xs])) (Foot.price (Precision.of_small (cap.pull ix) ?_))
  intro m
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp (item_mem xs m)
  rw [← eq]
  exact ok _ _ (List.mem_range.mp hv)

theorem Foot.current (list : Fast src x (fun j => row (demand (n j)) (ys j)))
    (s : Space src x) (ord : Bound src n) (ok : ∀ j, ∀ a ∈ ys j, a.id < n j)
    (le : ∀ j, k j ≤ (ys j).length) :
    Foot src (fun j => Amount.data (n j) (Amount.current (ys j) (k j))) := by
  obtain ⟨m,b,bound,h⟩ := list.allocLimits s ok
  have step : Bound src (fun j => Bit.allocStep (m j)) :=
    (((bound.add (.const _ 1)).add bound).add bound).add (.const _ 1)
  have cap := step.mul ((list.dlen s).mono le)
  have fit j := Amount.sized (h j).2.2 (h j).1 (h j).2.1 (k j) (le j)
  refine (Foot.price (Precision.of_small cap ?_)).pair (Foot.heights ord cap ?_)
  · intro j
    obtain ⟨_,pos,sz,val,_⟩ := fit j
    exact val.small pos sz
  · intro j v hv
    obtain ⟨_,pos,sz,_,val⟩ := fit j
    exact (val _ hv).small pos sz

end KMST.RAM
