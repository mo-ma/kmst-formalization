import KMSTRAM.Boost.Charges

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

open Purchase

def crossingIndex (f : Parcel → Rat) (v : Rat) (ps : List Parcel) :=
  (List.range ps.length).find? (fun m => decide (v ≤ KMST.total f (ps.take (m+1))))

def crossingCount (f : Parcel → Rat) (v : Rat) (ps : List Parcel) :=
  match crossingIndex f v ps with
  | none => ps.length
  | some m => m+1

theorem crossingCount_le (f : Parcel → Rat) (v : Rat) (ps : List Parcel) :
    crossingCount f v ps ≤ ps.length := by
  unfold crossingCount;split
  · exact Nat.le_refl _
  · next eq => exact List.mem_range.mp (List.mem_of_find?_eq_some eq)

theorem crossing_succ (f : Parcel → Rat) (v : Rat) (p : Parcel) (ps : List Parcel) :
    crossingCount f v (p::ps) =
      if v ≤ f p then 1 else crossingCount f (v-f p) ps+1 := by
  have eq : crossingIndex f v (p::ps) =
      if v ≤ f p then some 0 else (crossingIndex f (v-f p) ps).map Nat.succ := by
    rw [crossingIndex,List.length_cons,List.range_succ_eq_map,List.find?_cons,List.find?_map]
    have test : ((fun m => decide (v ≤ KMST.total f ((p::ps).take (m+1)))) ∘ Nat.succ) =
        (fun m => decide (v-f p ≤ KMST.total f (ps.take (m+1)))) := by
      funext m
      simp only [Function.comp_apply,List.take_succ_cons,KMST.total]
      grind
    rw [test]
    by_cases le : v ≤ f p <;> simp [KMST.total,Rat.add_zero,le,crossingIndex]
  rw [crossingCount,eq]
  by_cases le : v ≤ f p
  · rw [if_pos le,if_pos le]
  · rw [if_neg le,if_neg le,crossingCount];cases crossingIndex f (v-f p) ps <;> rfl

theorem split_eq (f : Parcel → Rat) (v : Rat) (ps : List Parcel) :
    Boost.untilGain f v ps =
      (ps.take (crossingCount f v ps),ps.drop (crossingCount f v ps)) := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    rw [Boost.untilGain,crossing_succ]
    split
    · rfl
    · rw [ih];simp

theorem Problem.netSum (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (seq : Fast src x (fun j => row parcel (ps j))) (ok : ∀ j, Checked (i j) (ps j)) :
    Fraction src x (fun j => KMST.total (Boost.net (i j) []) (ps j)) := by
  let ix (m : Slots ps) := m.1
  have arg := Fast.id (fun m : Slots ps => src m.1) (fun m => .pair (x m.1) (parcel (item ps m)))
  have sub := (h.pull ix).comp arg.fst (seq.slots h.space)
  refine seq.dtotal h.space (fun j => Boost.net (i j) []) ?_
  exact (sub.net (fun m => valid m.1) (Fast.nil _ _ parcel) (by intro m p hp;cases hp)
    arg.snd (fun m => ok m.1 _ (item_mem ps m))).run

theorem Problem.crossCount (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (threshold : Fraction src x v)
    (seq : Fast src x (fun j => row parcel (ps j))) (ok : ∀ j, Checked (i j) (ps j)) :
    Counter src x (fun j => crossingCount (Boost.net (i j) []) (v j) (ps j)) := by
  let idx j := List.range (ps j).length
  let ix (m : Slots idx) := m.1
  let pos (m : Slots idx) := item idx m
  have bd := seq.len h.space
  have ord := seq.length.range bd
  have bound : Bound (fun m : Slots idx => src m.1) pos :=
    (bd.pull ix).mono (fun m => Nat.le_of_lt (List.mem_range.mp (item_mem idx m)))
  have arg := Fast.id (fun m : Slots idx => src m.1) (fun m => .pair (x m.1) (.atom (pos m)))
  have sub := (h.pull ix).comp arg.fst (ord.slots h.space)
  have pre := (arg.fst.comp (seq.pull ix)).take (arg.snd.succ bound) (bd.pull ix)
  have gain := sub.netSum (fun m => valid m.1) pre (fun m p hp =>
    ok m.1 p (List.take_subset _ _ hp))
  have check := Decides.priceLE ((threshold.pull ix).comp arg.fst) gain
  have hit := ord.find (ord.len h.space)
    (fun j m => decide (v j ≤ KMST.total (Boost.net (i j) []) ((ps j).take (m+1))))
    (check.congr (by simp [ix,pos,idx]))
  let found j := crossingIndex (Boost.net (i j) []) (v j) (ps j)
  refine ⟨hit.byOption (fun j r => .atom (match r with
    | none => (ps j).length
    | some p => p+1)) seq.length ?_,bd.mono (fun _ => crossingCount_le _ _ _)⟩
  let iy (m : Present found) := m.val
  have val := Fast.id (fun m : Present found => src m.val)
    (fun m => .pair (x m.val) (.atom (payloadOf found m)))
  refine val.snd.succ ((bd.pull iy).mono ?_)
  intro m
  have eq : found m.val = some (payloadOf found m) := (Option.some_get m.property).symm
  exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some eq))

end KMST.RAM
