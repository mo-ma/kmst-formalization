import KMST.Encoding
import KMST.Reduction

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A padded geometric grid depending only on the binary input length.
Used in intermediate size estimates. The final algorithms use the bottleneck. -/
namespace KMST

private theorem tree_range {G : Graph} {vs : List Nat} {es : List Edge}
    (b : Builds G vs es) (k : Nat) :
    let D : Rat := ((2^bits (G.encode k) : Nat) : Rat)
    let c := total Edge.weight es
    c ≤ (es.length : Rat) * D ∧ 0 ≤ c ∧ (0 < c → 1 ≤ c * D) := by
  induction b with
  | start => simp only [total, List.length_nil]; grind
  | @attach vs es e prev he _ _ ih =>
    obtain ⟨h1, h2⟩ := edge_bounds he k
    have hp := e.nonneg
    have hd := Rat.natCast_nonneg (a := 2^bits (G.encode k))
    have ha := Rat.mul_nonneg hp hd
    have hb := Rat.mul_nonneg ih.2.1 hd
    simp only [total, List.length_cons, Rat.natCast_add]
    by_cases p : 0 < e.weight
    · have := h2 p
      grind
    · grind

theorem feasible_range {G : Graph} {t : Tree} {k : Nat} (ht : Feasible G k t)
    (cap : k ≤ G.n) (pos : 0 < t.cost) :
    let D : Rat := ((2^bits (G.encode k) : Nat) : Rat)
    t.cost ≤ D * D ∧ 1 ≤ t.cost * D := by
  obtain ⟨hu, _, hl⟩ := tree_range ht.tree k
  have hn := word_bound (xs := G.encode k) (a := G.n) (by simp [Graph.encode])
  have hcount := ht.tree.count
  have hq := ht.quota
  have hle : t.edges.length ≤ 2^bits (G.encode k) := by omega
  exact ⟨Rat.le_trans hu (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr hle) Rat.natCast_nonneg), hl pos⟩

namespace Grid

private theorem pow_add (x : Rat) (m n : Nat) : x^(m+n) = x^m * x^n := by
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ x n, Rat.mul_assoc]

theorem bernoulli {e : Rat} (he : 0 ≤ e) (m : Nat) :
    1 + (m : Rat)*e ≤ (1+e)^m := by
  induction m with
  | zero => rw [Rat.pow_zero]; grind
  | succ m ih =>
    have hn := Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.mul_nonneg he he)
    have := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+e by grind)
    rw [Rat.pow_succ, Rat.natCast_add]
    grind

theorem doubling {e : Rat} (he : 0 ≤ e) {m : Nat} (block : 1 ≤ (m : Rat)*e)
    (N : Nat) : ((2^N : Nat) : Rat) ≤ (1+e)^(m*N) := by
  induction N with
  | zero => rw [Nat.mul_zero, Rat.pow_zero]; decide
  | succ N ih =>
    have h := bernoulli he m
    have two : (2 : Rat) ≤ (1+e)^m := by grind
    have a := Rat.mul_le_mul_of_nonneg_right ih (show (0 : Rat) ≤ 2 by decide)
    have b := Rat.mul_le_mul_of_nonneg_left two
      (Rat.pow_nonneg (n := m*N) (show 0 ≤ 1+e by grind))
    rw [Nat.mul_succ, pow_add, Nat.pow_succ, Rat.natCast_mul]
    grind

private theorem between {p : Parameters} {B C : Rat} (he : 0 ≤ p.eta)
    (hb : 0 ≤ B) (lower : B ≤ C) (n : Nat) (upper : C ≤ B * (1+p.eta)^n) :
    ∃ i ≤ n, Guess p (B * (1+p.eta)^i) C := by
  induction n with
  | zero =>
    rw [Rat.pow_zero, Rat.mul_one] at upper
    refine ⟨0, Nat.le_refl _, ?_⟩
    rw [Rat.pow_zero, Rat.mul_one]
    have := Rat.mul_nonneg he hb
    exact ⟨hb, lower, by grind⟩
  | succ n ih =>
    by_cases h : C ≤ B * (1+p.eta)^n
    · obtain ⟨i, hi, good⟩ := ih h
      exact ⟨i, by omega, good⟩
    · rw [Rat.pow_succ] at upper
      exact ⟨n, by omega, Rat.mul_nonneg hb (Rat.pow_nonneg (by grind)), by grind, by grind⟩

def grid (p : Parameters) (m N : Nat) : List Rat :=
  let r := 1 + p.eta
  (List.range (3*(m*N)+1)).map fun i => (1 / r^(m*N)) * r^i

theorem count (p : Parameters) (m N : Nat) : (grid p m N).length = 3*(m*N)+1 := by
  simp [grid]

theorem covers {p : Parameters} (v : p.Valid) {m N : Nat} (block : 1 ≤ (m : Rat)*p.eta)
    {C : Rat} (pos : 0 < C)
    (lo : 1 ≤ C * ((2^N : Nat) : Rat))
    (hi : C ≤ ((2^N : Nat) : Rat) * ((2^N : Nat) : Rat)) :
    ∃ B ∈ grid p m N, Guess p B C := by
  let q := 1+p.eta
  let R := q^(m*N)
  have he := Rat.le_of_lt v.etaLo
  have hr : 0 < R := Rat.pow_pos (show 0 < q by unfold q; grind)
  have hd : ((2^N : Nat) : Rat) ≤ R := doubling he block N
  have h₁ := Rat.mul_le_mul_of_nonneg_left hd (Rat.le_of_lt pos)
  have h₂ := Rat.mul_le_mul_of_nonneg_left hd (Rat.natCast_nonneg (a := 2^N))
  have h₃ := Rat.mul_le_mul_of_nonneg_right hd (Rat.le_of_lt hr)
  have cancel : 1 / R * R = 1 := Rat.div_mul_cancel (by grind)
  have bs : 0 ≤ 1/R := Rat.le_of_mul_le_mul_right (by grind) hr
  have bl : 1/R ≤ C := Rat.le_of_mul_le_mul_right (by grind) hr
  have bu : C ≤ 1/R * q^(3*(m*N)) := by
    rw [show 3*(m*N) = m*N + (m*N + m*N) by omega, pow_add, pow_add,
      ← Rat.mul_assoc, cancel, Rat.one_mul]
    exact Rat.le_trans hi (Rat.le_trans h₂ h₃)
  obtain ⟨i, hi', hit⟩ := between he bs bl (3*(m*N)) bu
  exact ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩, hit⟩

theorem actual {G : Graph} {t : Tree} {k : Nat} (ht : Feasible G k t) (cap : k ≤ G.n)
    (pos : 0 < t.cost) :
    ∃ B ∈ grid explicit resolution (bits (G.encode k)), Guess explicit B t.cost := by
  have hr := feasible_range ht cap pos
  exact covers parameters_valid (by rw [resolution_eta];exact Rat.le_refl) pos hr.2 hr.1

end Grid
end KMST
