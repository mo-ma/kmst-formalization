import Std

/-! §4.1. Bisection on the normalized segment. 'calls' counts midpoint
evaluations and 'work' sums their supplied costs. Rational arithmetic in
this pure implementation is not charged as a constant-time RAM operation. -/
namespace KMST.Search

structure Result where
  lo : Rat
  hi : Rat
  calls : Nat
  work : Nat
  deriving Repr

abbrev Query := Rat → Bool × Nat

def bisect (ask : Query) : Nat → Rat → Rat → Result
  | 0, a, b => ⟨a, b, 0, 0⟩
  | n+1, a, b =>
    let m := (a + b)/2
    let q := ask m
    let r := if q.1 then bisect ask n a m else bisect ask n m b
    {r with calls := r.calls + 1, work := r.work + q.2}

structure Invariant (ask : Query) (n cost : Nat) (a b : Rat) (r : Result) : Prop where
  left : a ≤ r.lo
  right : r.hi ≤ b
  ordered : r.lo ≤ r.hi
  low : (ask r.lo).1 = false
  high : (ask r.hi).1 = true
  width : (r.hi - r.lo) * ((2^n : Nat) : Rat) = b - a
  calls : r.calls = n
  work : r.work ≤ n * cost

/-- No monotonicity or continuity of the Boolean oracle is needed. -/
theorem invariant (ask : Query) (cost : Nat)
    (bounded : ∀ x, 0 ≤ x → x ≤ 1 → (ask x).2 ≤ cost)
    (n : Nat) {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (lo : (ask a).1 = false) (hi : (ask b).1 = true) :
    Invariant ask n cost a b (bisect ask n a b) := by
  induction n generalizing a b with
  | zero =>
    simp only [bisect]
    constructor <;> simp_all <;> grind
  | succ n ih =>
    let m := (a+b)/2
    have am : a ≤ m := by unfold m; grind
    have mb : m ≤ b := by unfold m; grind
    have hcost := bounded m (Rat.le_trans ha am) (Rat.le_trans mb hb)
    rw [bisect]
    cases hm : (ask m).1 with
    | true =>
      have h := ih ha am (Rat.le_trans mb hb) lo hm
      obtain ⟨hl, hr, ho, hf, ht, hw, hc, hk⟩ := h
      simp only [if_true]
      refine ⟨hl, Rat.le_trans hr mb, ho, hf, ht, ?_, congrArg Nat.succ hc, ?_⟩
      · rw [Nat.pow_succ, Rat.natCast_mul]
        unfold m at *
        grind
      · rw [Nat.succ_mul]
        exact Nat.add_le_add hk hcost
    | false =>
      have h := ih (Rat.le_trans ha am) mb hb hm hi
      obtain ⟨hl, hr, ho, hf, ht, hw, hc, hk⟩ := h
      simp only [Bool.false_eq_true, if_false]
      refine ⟨Rat.le_trans am hl, hr, ho, hf, ht, ?_, congrArg Nat.succ hc, ?_⟩
      · rw [Nat.pow_succ, Rat.natCast_mul]
        unfold m at *
        grind
      · rw [Nat.succ_mul]
        exact Nat.add_le_add hk hcost

/-- For a boundary in [0,1] only the denominator bound is needed. -/
def Boundary (J : Nat) (x : Rat) : Prop :=
  ∃ a b : Nat, 0 < b ∧ b ≤ 2^J ∧ x * (b : Rat) = a

theorem separation {J : Nat} {x y : Rat} (hx : Boundary J x) (hy : Boundary J y)
    (hxy : x < y) : 1 ≤ (y-x) * ((2^(2*J) : Nat) : Rat) := by
  obtain ⟨a, b, hb, hb', ex⟩ := hx
  obtain ⟨c, d, hd, hd', ey⟩ := hy
  have pos := Rat.mul_pos (Rat.natCast_pos.mpr hb) (Rat.natCast_pos.mpr hd)
  have hlt := Rat.mul_lt_mul_of_pos_right hxy pos
  have eqx : x * ((b : Rat) * d) = ↑(a*d) := by
    rw [← Rat.mul_assoc, ex, Rat.natCast_mul]
  have eqy : y * ((b : Rat) * d) = ↑(c*b) := by
    rw [Rat.mul_comm (b : Rat), ← Rat.mul_assoc, ey, Rat.natCast_mul]
  rw [eqx, eqy] at hlt
  have inc : a*d + 1 ≤ c*b := Rat.natCast_lt_natCast.mp hlt
  have hi := Rat.natCast_le_natCast.mpr inc
  rw [Rat.natCast_add, ← eqx, ← eqy] at hi
  have cap : b*d ≤ 2^(2*J) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_le_mul hb' hd'
  have hu := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr cap)
    (show 0 ≤ y-x by grind)
  rw [Rat.natCast_mul] at hu
  grind

theorem unique {ask : Query} {J cost : Nat} {r : Result}
    (h : Invariant ask (2*J+1) cost 0 1 r)
    {x y : Rat} (hx : Boundary J x) (hy : Boundary J y)
    (ix : r.lo ≤ x ∧ x ≤ r.hi) (iy : r.lo ≤ y ∧ y ≤ r.hi) : x = y := by
  have hw := h.width
  rw [Nat.pow_succ, Rat.natCast_mul] at hw
  have close : ∀ u v : Rat, r.lo ≤ u → v ≤ r.hi → Boundary J u → Boundary J v → ¬u < v := by
    intro u v hu hv bu bv huv
    have hs := separation bu bv huv
    have hd := Rat.mul_le_mul_of_nonneg_right
      (show v-u ≤ r.hi-r.lo by grind) (Rat.natCast_nonneg (a := 2^(2*J)))
    grind
  have := close x y ix.1 iy.2 hx hy
  have := close y x iy.1 ix.2 hy hx
  grind

def bits (M n : Nat) := 100 * (M+n+1)^2
def rounds (M n : Nat) := 2 * bits M n + 1

theorem calls_polynomial (M n : Nat) :
    rounds M n = 200 * (M+n+1)^2 + 1 := by unfold rounds bits; omega

theorem locate (ask : Query) (M n cost : Nat)
    (bounded : ∀ x, 0 ≤ x → x ≤ 1 → (ask x).2 ≤ cost)
    (h₀ : (ask 0).1 = false) (h₁ : (ask 1).1 = true) :
    let r := bisect ask (rounds M n) 0 1
    Invariant ask (rounds M n) cost 0 1 r ∧
    ∀ x y, Boundary (bits M n) x → Boundary (bits M n) y →
      (r.lo ≤ x ∧ x ≤ r.hi) → (r.lo ≤ y ∧ y ≤ r.hi) → x = y := by
  have hr := invariant ask cost bounded (rounds M n) Rat.le_refl
    (by decide : (0 : Rat) ≤ 1) Rat.le_refl h₀ h₁
  exact ⟨hr, fun _ _ => unique hr⟩

end KMST.Search
