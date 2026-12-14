import KMST.IntegerCosts.Transfer

/-! Appendix B. Guess the cost on the original rational input in powers
of 1 + η starting at the minimum bottleneck. No rounded metric is used. -/
namespace KMST.Boost
open IntegerCosts
set_option autoImplicit false
local instance priceTuning : Tuning := numerical

def powers (k : Nat) :=
  (List.range (fuel k+1)).map (fun j => (1+explicit.eta)^j)

def prices (G : Graph) (k : Nat) :=
  ((powers k).filter fun z => decide (z ≤ ((k-1:Nat):Rat))).map
    (fun z => tau G k * z)

theorem nonnegative {G : Graph} {k : Nat} {B : Rat} (h : B ∈ prices G k) : 0 ≤ B := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hz).1
  exact Rat.mul_nonneg (peak_spec (anchor G k)).1 (Rat.pow_nonneg (by decide +kernel))

private theorem between {q C : Rat} (lo : q ≤ C) (nn : 0 ≤ q)
    (n : Nat) (hi : C ≤ q*(1+explicit.eta)^n) :
    ∃ j ≤ n, Guess explicit (q*(1+explicit.eta)^j) C := by
  have he := Rat.le_of_lt parameters_valid.etaLo
  induction n with
  | zero =>
    rw [Rat.pow_zero,Rat.mul_one] at hi
    refine ⟨0,Nat.le_refl _,?_⟩
    rw [Rat.pow_zero,Rat.mul_one]
    exact ⟨nn,lo,by have := Rat.mul_nonneg he nn;grind⟩
  | succ n ih =>
    by_cases h : C ≤ q*(1+explicit.eta)^n
    · obtain ⟨j,hj,g⟩ := ih h
      exact ⟨j,by omega,g⟩
    · rw [Rat.pow_succ] at hi
      exact ⟨n,by omega,Rat.mul_nonneg nn (Rat.pow_nonneg (by grind)),by grind,by grind⟩

theorem prices_cover {G : Graph} {k : Nat} {O : Tree}
    (c : Connected G) (p : 0 < k) (b : k ≤ G.n) (opt : Optimal G k O)
    (pos : 0 < O.cost) : ∃ B ∈ prices G k, Guess explicit B O.cost := by
  obtain ⟨tree,lb⟩ := IntegerCosts.threshold c p b
  have lo := Rat.le_trans (lb O opt.1) (peak_cost O)
  have hi : O.cost ≤ tau G k * ((k-1:Nat):Rat) := by
    apply Rat.le_trans (opt.2 _ tree)
    have le := sum_le _ _ (peak_spec (anchor G k)).2
    rw [edges tree, Rat.mul_comm] at le
    exact le
  have nn : 0 ≤ tau G k := (peak_spec (anchor G k)).1
  have hp : 0 < tau G k := by
    by_cases h : tau G k = 0
    · rw [h,Rat.zero_mul] at hi; grind
    · grind
  have cover := Grid.doubling (Rat.le_of_lt parameters_valid.etaLo)
    (m := resolution) (by rw [resolution_eta];exact Rat.le_refl) (k.log2+1)
  have size : k-1 ≤ 2^(k.log2+1) :=
    Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt Nat.lt_log2_self)
  have bound := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (Rat.natCast_le_natCast.mpr size) cover) nn
  obtain ⟨j,hj,g⟩ := between lo nn _ (Rat.le_trans hi bound)
  have keep := Rat.le_of_mul_le_mul_left (Rat.le_trans g.below hi) hp
  have index : j < fuel k + 1 := by rw [fuel_pos p]; omega
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr index,rfl⟩,decide_eq_true keep⟩,rfl⟩,g⟩

end KMST.Boost
