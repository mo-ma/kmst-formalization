import KMST.Bit.Input

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Dyadic bounds that apply to every branch of a bisection, even if a
bad outer guess violates the bracketing assumptions for correctness. -/
namespace KMST.Bit
open Param Search

variable {n m d j : Nat} {x y : Rat} {r : Result}

def Dyadic (n : Nat) (x : Rat) := Word (2^n) (2^n) x

theorem Dyadic.small (h : Dyadic n x) : Small n x :=
  from_word h (Nat.pow_pos (by decide)) (Nat.le_refl _) (Nat.le_refl _)

theorem Dyadic.next (h : Dyadic n x) : Dyadic (n+1) x := by
  unfold Dyadic;rw [Nat.pow_succ];exact Word.widen h 2

theorem Dyadic.mid (a : Dyadic n x) (b : Dyadic n y) : Dyadic (n+1) ((x+y)/2) := by
  unfold Dyadic
  rw [Nat.pow_succ]
  have h := Word.half (Word.plus a b)
  rw [← Nat.mul_two] at h
  exact h

structure Bracket (n : Nat) (r : Result) : Prop where
  left : 0 ≤ r.lo
  order : r.lo ≤ r.hi
  right : r.hi ≤ 1
  low : Dyadic n r.lo
  high : Dyadic n r.hi
  calls : r.calls = n

theorem bisect_spec (ask : Query) (n : Nat) : Bracket n (bisect ask n 0 1) := by
  have aux (k m : Nat) (a b : Rat) (da : Dyadic m a) (db : Dyadic m b)
      (lo : 0 ≤ a) (le : a ≤ b) (hi : b ≤ 1) :
      let r := bisect ask k a b
      0 ≤ r.lo ∧ r.lo ≤ r.hi ∧ r.hi ≤ 1 ∧ Dyadic (m+k) r.lo ∧ Dyadic (m+k) r.hi ∧ r.calls = k := by
    induction k generalizing m a b with
    | zero => exact ⟨lo,le,hi,da,db,rfl⟩
    | succ k ih =>
      have h := da.mid db
      have l : a ≤ (a+b)/2 := by grind
      have u : (a+b)/2 ≤ b := by grind
      rw [bisect,show m+(k+1) = (m+1)+k by omega]
      split
      · obtain ⟨p,q,s,v,w,t⟩ := ih _ _ _ da.next h lo l (Rat.le_trans u hi)
        exact ⟨p,q,s,v,w,congrArg Nat.succ t⟩
      · obtain ⟨p,q,s,v,w,t⟩ := ih _ _ _ h db.next (Rat.le_trans lo l) u hi
        exact ⟨p,q,s,v,w,congrArg Nat.succ t⟩
  have a : Dyadic 0 0 := Word.zero _ _
  have b : Dyadic 0 1 := Word.self _
  obtain ⟨l,o,u,low,high,count⟩ := aux n 0 _ _ a b Rat.le_refl (by decide) Rat.le_refl
  rw [Nat.zero_add] at low high
  exact ⟨l,o,u,low,high,count⟩

theorem boundary_small (b : Boundary j x) (cap : x ≤ 1) : Small j x := by
  obtain ⟨u,v,pos,le,eq⟩ := b
  have h := Rat.mul_le_mul_of_nonneg_right cap (Rat.natCast_nonneg (a := v))
  rw [eq,Rat.one_mul] at h
  have size := Nat.le_trans (Rat.natCast_le_natCast.mp h) le
  exact from_word (D := v) (B := u)
    ⟨u,by rw [Rat.intCast_natCast];exact eq,by simp⟩ pos le size

theorem Bracket.intersection (a : Bracket n r) {rows : List Form}
    (high : weak rows r.hi) (size : ∀ f ∈ rows, f.Sized j) (le : j ≤ n) :
    Small n (intersect r rows).1 := by
  obtain ⟨l,u,hit,_⟩ := raise_spec a.order ((weak_iff high).mpr high)
  unfold intersect
  rcases hit with eq|mem
  · rw [eq];exact a.low.small
  have lo := Rat.le_trans a.left l
  have hi := Rat.le_trans u a.right
  exact (boundary_small (cut_bounds size _ mem lo hi) hi).mono le

theorem rounds_mono (a : n ≤ m) (b : d ≤ j) : rounds n d ≤ rounds m j := by
  rw [calls_polynomial,calls_polynomial]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (show n+d+1 ≤ m+j+1 by omega) _)) _

end KMST.Bit
