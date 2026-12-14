import KMST.Boost.Coverage

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r loss H L : Rat} {k : Nat} {T : Trace} {t : Tree}

def Ready (i : Input) (base seq : List Parcel) (floor : Rat) :=
  ∀ pre, pre <+: seq → floor ≤ gain i (base++pre)

theorem stage (ok : Unique i moving)
    (lo : x ≤ gain i fixed) (hi : x ≤ gain i fixed+total (net i fixed) moving) :
    Ready i fixed (order (net i fixed) moving) x := by
  intro pre h
  have le := gain_lower (ok.sub (perm _ _) h) fixed
  rcases prefixes h with good|good <;> grind

theorem stage_full (ok : Owned i moving) (lo : x ≤ gain i fixed)
    (hi : x ≤ gain i (fixed++moving)) :
    Ready i fixed (order (net i fixed) moving) x := by
  rw [gain_add ok] at hi
  exact stage ok.unique lo hi

theorem stage_rest (ok : Owned i ys) (divided : (ls++rs).Perm ys)
    (lo : x ≤ total (net i []) ls) (hi : x ≤ gain i ys) :
    Ready i ls (order (net i []) rs) x := by
  intro pre h
  have permAll : (ls++order (net i []) rs).Perm ys :=
    ((perm _ _).append_left ls).trans divided
  have pr : ls ++ pre <+: ls ++ order (net i []) rs := by
    obtain ⟨suffix,eq⟩ := h
    exact ⟨suffix,by rw [List.append_assoc,eq]⟩
  have le := gain_lower (ok.unique.sub permAll pr) []
  rw [gain_nil,List.nil_append,Rat.zero_add,total_append] at le
  rw [← gain_full ok,← total_perm _ divided,total_append] at hi
  rcases prefixes h with good|good <;> grind

def parts (i : Input) (x : Rat) (ps ds : List Parcel) :=
  select x (gain i ps) (net i []) (net i ps) ds

structure Passage (i : Input) (ps ds ls rs : List Parcel) (floor : Rat) : Prop where
  split : (ls++rs).Perm ds
  add : Ready i ps (order (net i ps) ls) floor
  undo : Ready i ls (order (net i ls) ps) floor
  finish : Ready i ls (order (net i []) rs) floor

theorem passage (first : Owned i ps) (second : Owned i ds) (lp : 0 ≤ loss)
    (size : ∀ p ∈ ds, fee p ≤ loss)
    (ok : Saddle x (gain i ps) (gain i ds) (total fee ps)) :
    let split := parts i x ps ds
    Passage i ps ds split.1 split.2 (x-loss) := by
  intro split
  have chosen : (split.1++split.2).Perm ds ∧
      x ≤ total (net i []) split.1 ∧ x-loss ≤ gain i ps+total (net i ps) split.1 :=
    select_spec ok (gain_full second) (net_total second ps)
      (fun p hp => by have := net_paid i ps p;have := size p hp;grind)
  obtain ⟨eq,alone,both⟩ := chosen
  have unique := second.unique.sub eq (List.prefix_append _ _)
  have left := gain_lower unique []
  rw [gain_nil,Rat.zero_add,List.nil_append] at left
  have right := gain_lower unique ps
  rw [gain_perm i List.perm_append_comm] at right
  have := ok.small
  have := ok.large
  exact ⟨eq, stage unique (by grind) both,stage_full first (by grind) (by grind),
    stage_rest second eq (by grind) (by grind)⟩

end KMST.Boost
