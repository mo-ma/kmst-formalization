import KMST.Boost.Direct

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

open Param
namespace Sweep
variable {U z : Rat}

def atTime (i : Input) (U x : Rat) := point i (line i.price U) x

theorem atZero (i : Input) (U : Rat) : atTime i U 0 = i := by
  simp [atTime,point,line,Search.Form.eval,Rat.mul_zero,Rat.add_zero,i.priceNonneg]

theorem interval (cap : i.price ≤ U) (lo : 0 ≤ z) (hi : z ≤ 1) :
    i.price ≤ (atTime i U z).price ∧ (atTime i U z).price ≤ U := by
  have le := line_ge cap lo
  rw [atTime,price i (Rat.le_trans i.priceNonneg le)]
  have := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ U-i.price by grind)
  exact ⟨le,by unfold line Search.Form.eval;grind⟩

theorem atOne (cap : i.price ≤ U) : (atTime i U 1).price = U := by
  rw [atTime,price i (Rat.le_trans i.priceNonneg (line_ge cap (by decide +kernel)))]
  unfold line Search.Form.eval
  grind

theorem select_eq (i : Input) (ps : List Parcel) (B U : Rat) (k : Nat) (x : Rat) :
    selected i (enabled i ps) B U k x = start (atTime i U x) k B ps := by
  simp only [selected,start,atTime];split <;> rfl

inductive Result where
  | answer (t : Tree)
  | violation (x : Rat)
  | short

/-- Only the limiting price pays for the interpolated tree. An unaffordable
full side there supplies a violation even if every sample was affordable. -/
def travel (i : Input) (ps : List Parcel) (B U : Rat) (k : Nat) : Result :=
  let j := enabled i ps
  if k ≤ size (selected i j B U k 1) then
    let r := bracket i j B U k
    let z := boundary i j B U k r
    let u := atTime i U z
    if threshold B ≤ First.value u k ∧ gain u ps < excess u k B then .violation z
    else .answer (answer i k U ps z (action i j B U k r z))
  else .short

def Spec (i : Input) (ps : List Parcel) (B U : Rat) (k : Nat) : Result → Prop
  | .answer t => Output i B k t
  | .violation z =>
    let u := atTime i U z
    0 ≤ z ∧ z ≤ 1 ∧ 0 ≤ X u k B ∧ a < F u k B ps+bill B ps
  | .short => size (start (atTime i U 1) k B ps) < k

theorem travel_spec (h : Setup i B k) (safe : Safe i B ps) (owned : Owned i ps)
    (le : i.price ≤ U) (small : size (start i k B ps) < k) :
    Spec i ps B U k (travel i ps B U k) := by
  rw [travel]
  dsimp only
  split
  · next big =>
    have plan : Plan i (enabled i ps) B U k :=
      ⟨rfl,h.conn,connected h.conn _ _ _,h.valid,h.valid,le,
       by rw [select_eq,atZero];exact small,big⟩
    have loc := resolve plan
    let j := enabled i ps
    let z := boundary i j B U k (bracket i j B U k)
    let u := atTime i U z
    have later : Setup u B k := h.atPoint _ _
    split
    · next bad =>
      have low : threshold B ≤ First.value u k := bad.1
      have lt : gain u ps < excess u k B := bad.2
      have nn : 0 ≤ X u k B := by
        apply Rat.le_of_mul_le_mul_right _ h.unit
        rw [X,Rat.div_mul_cancel (by have := h.unit;grind)]
        unfold excess;grind
      have neg : gain u ps/unitCost B < X u k B := by
        apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt h.unit)
        have nz : unitCost B ≠ 0 := by have := h.unit;grind
        rw [X,Rat.div_mul_cancel nz,Rat.div_mul_cancel nz];exact lt
      rw [later.identity] at neg
      exact ⟨loc.nn,loc.cap,nn,show a < F u k B ps+bill B ps by grind⟩
    · next good =>
      apply answer_spec h safe owned (action_spec loc)
      intro v high
      have vbad : ¬ gain v ps < excess v k B := fun bad => good ⟨high,bad⟩
      grind
  · next low =>
    rw [select_eq] at low
    exact Nat.lt_of_not_le low

end Sweep
end KMST.Boost
