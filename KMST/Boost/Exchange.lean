import KMST.Boost.Segments

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

/-- The middle stage can be scanned in either direction. Its initial point
is the selected part alone, and its final point includes the small tree. -/
def exchange (i : Input) (k : Nat) (B : Rat) (ps ds : List Parcel) : Tree :=
  let q := parts i (excess i k B) ps ds
  let ls := q.1
  if k ≤ size (enabled i (ps++ls)) then
    segment i k ps (order (net i ps) ls)
  else if k ≤ size (enabled i ls) then
    segment i k ls (order (net i ls) ps)
  else segment i k ls (order (net i []) q.2)

theorem Setup.exchange (h : Setup i B k)
    (sp : Safe i B ps) (sd : Safe i B ds) (first : Owned i ps) (second : Owned i ds)
    (ok : Saddle (excess i k B) (gain i ps) (gain i ds) (total fee ps))
    (small : size (enabled i ps) < k) (large : k ≤ size (enabled i ds)) :
    Output i B k (Boost.exchange i k B ps ds) := by
  let q := parts i (excess i k B) ps ds
  have stages : Passage i ps ds q.1 q.2 (excess i k B-loss B) :=
    passage first second h.loss_nn (fun p hp => (sd p hp).2) ok
  have s := sd.perm stages.split
  have left : Safe i B q.1 := s.sub (List.subset_append_left _ _)
  unfold Boost.exchange
  dsimp only
  split
  · next both =>
    apply h.segment (sp.append (left.perm (perm _ _))) stages.add
    rw [enabled_perm i ((perm _ _).append_left ps)]
    exact .inl ⟨small,both⟩
  · next both =>
    split
    · next alone =>
      apply h.segment (left.append (sp.perm (perm _ _))) stages.undo
      rw [enabled_perm i ((perm _ _).append_left q.1),enabled_perm i List.perm_append_comm]
      exact .inr ⟨Nat.lt_of_not_le both,alone⟩
    · next alone =>
      have pr := ((perm (net i []) q.2).append_left q.1).trans stages.split
      apply h.segment (sd.perm pr) stages.finish
      rw [enabled_perm i pr]
      exact .inl ⟨Nat.lt_of_not_le alone,large⟩

theorem Saddle.scale {D : Rat} (ok : Saddle (x/D) (H/D) (L/D) (b/D))
    (pos : 0 < D) : Saddle x H L b := by
  have eq (u : Rat) : u/D*D=u := Rat.div_mul_cancel (by grind)
  have hp := Rat.mul_pos ok.pos pos
  have lo := Rat.mul_le_mul_of_nonneg_right ok.small (Rat.le_of_lt pos)
  have hi := Rat.mul_lt_mul_of_pos_right ok.large pos
  have cr := Rat.mul_le_mul_of_nonneg_right ok.cross (Rat.le_of_lt (Rat.mul_pos pos pos))
  refine ⟨by rwa [eq] at hp,by rwa [eq,eq] at lo,by rwa [eq,eq] at hi,?_⟩
  have reorder (v w : Rat) : v*w*(D*D) = v*D*(w*D) := by grind
  calc
    x*b = x/D*(b/D)*(D*D) := by
      rw [reorder,eq,eq]
    _ ≤ _ := cr
    _ = H*(L-x) := by rw [reorder,eq];have := eq L;have := eq x;grind

end KMST.Boost
