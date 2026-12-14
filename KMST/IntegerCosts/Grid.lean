import KMST.IntegerCosts.Rounding
import KMST.Driver

namespace KMST.IntegerCosts
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [knobs : Tuning]

/-- Since resolution * η = 1 this is floor ((1+η)b) + 1. Stop at an out-of-range
sentinel so even discarded iterates have bounded word length. -/
def tick (s b : Nat) := min (b + b/resolution + 1) (upper s + 1)

def value (s : Nat) : Nat → Nat
  | 0 => lower s
  | j+1 => tick s (value s j)

def fuel (s : Nat) := resolution * (s*2).log2

theorem fuel_pos {s : Nat} (hs : 0 < s) : fuel s = resolution * (s.log2 + 1) := by
  unfold fuel
  rw [Nat.log2_def (n := s*2),if_pos (by omega),Nat.mul_div_cancel _ (by decide)]

def guesses (s : Nat) : List Rat :=
  (((List.range (fuel s)).map (value s)).filter fun b => decide (b ≤ upper s)).map
    (fun b : Nat => (b : Rat))

theorem bounded (s j : Nat) : value s j ≤ upper s + 1 := by
  cases j with
  | zero =>
    rw [value,upper]
    by_cases h : s = 0
    · simp [h,lower]
    · exact Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ (by omega))
  | succ j => exact Nat.min_le_right _ _

theorem count (s : Nat) : (guesses s).length ≤ resolution * (s.log2 + 1) := by
  by_cases h : s = 0
  · subst s; simp [guesses,fuel]
  unfold guesses
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_map,List.length_range,fuel_pos (by omega)];exact Nat.le_refl _)

theorem small {s : Nat} {B : Rat} (mem : B ∈ guesses s) :
    ∃ b ≤ upper s, B = (b : Rat) := by
  obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨b,of_decide_eq_true (List.mem_filter.mp h).2,rfl⟩

private theorem grows_fast (s n : Nat) (h : value s n ≤ upper s) :
    (lower s : Rat) * (1+explicit.eta)^n ≤ (value s n : Rat) := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.mul_one,value];exact Rat.le_refl
  | succ n ih =>
    let b := value s n
    have eq : value s (n+1) = b + b/resolution + 1 := by
      rw [value,tick] at *
      unfold b
      omega
    have prev := ih (Nat.le_trans (Nat.le_trans (Nat.le_add_right b (b/resolution))
      (Nat.le_add_right _ 1)) (eq ▸ h : b + b/resolution + 1 ≤ upper s))
    have rate := Rat.mul_le_mul_of_nonneg_right prev
      (show (0:Rat) ≤ 1+explicit.eta by have := parameters_valid.etaLo; grind)
    have pos : 0 < resolution := Nat.lt_of_lt_of_le (by decide) resolution_ge
    have inc : b ≤ resolution * (b/resolution + 1) := by
      have := Nat.div_add_mod b resolution
      have := Nat.mod_lt b pos
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have step := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr inc)
      (Rat.le_of_lt parameters_valid.etaLo)
    rw [Rat.natCast_mul,Rat.mul_comm (resolution:Rat),Rat.mul_assoc,resolution_eta,
      Rat.mul_one,Rat.natCast_add,show ((1:Nat):Rat) = 1 from rfl] at step
    rw [Rat.pow_succ,← Rat.mul_assoc]
    apply Rat.le_trans rate
    rw [eq,Rat.natCast_add,Rat.natCast_add,show ((1:Nat):Rat) = 1 from rfl]
    change (b:Rat)*(1+explicit.eta) ≤ _
    grind

private theorem trans {a b c : Rat} (h : a < b) (j : b ≤ c) : a < c := by grind

private theorem beyond {s : Nat} (hs : 0 < s) : upper s < value s (fuel s) := by
  by_cases h : value s (fuel s) ≤ upper s
  · have grow := grows_fast s _ h
    rw [fuel_pos hs] at grow h ⊢
    have hi := Grid.doubling (Rat.le_of_lt parameters_valid.etaLo)
      (m := resolution) (by rw [resolution_eta]; exact Rat.le_refl) (s.log2+1)
    have ds : (s:Rat) < ((2^(s.log2+1) : Nat) : Rat) := Rat.natCast_lt_natCast.mpr Nat.lt_log2_self
    have lo : 0 < (lower s : Rat) := Rat.natCast_pos.mpr (Nat.mul_pos M_pos hs)
    have big := Rat.mul_lt_mul_of_pos_left (trans ds hi) lo
    have le := Rat.natCast_le_natCast.mpr h
    rw [upper,Rat.natCast_mul] at le
    exact False.elim (Rat.not_lt.mpr (Rat.le_trans grow le) big)
  · omega

theorem covers {s C : Nat} (hs : 0 < s) (lo : lower s ≤ C) (hi : C ≤ upper s) :
    ∃ B ∈ guesses s, Guess explicit B (C : Rat) := by
  have cross (n : Nat) (above : C < value s n) :
      ∃ j < n, value s j ≤ C ∧ C < value s (j+1) := by
    induction n with
    | zero => rw [value] at above;omega
    | succ n ih =>
      by_cases h : value s n ≤ C
      · exact ⟨n,by omega,h,above⟩
      obtain ⟨j,hj,ok⟩ := ih (by omega)
      exact ⟨j,by omega,ok⟩
  obtain ⟨j,hj,below,above⟩ := cross _ (Nat.lt_of_le_of_lt hi (beyond hs))
  let b := value s j
  have mem : (b:Rat) ∈ guesses s := List.mem_map.mpr ⟨b,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,decide_eq_true (Nat.le_trans below hi)⟩,rfl⟩
  refine ⟨_,mem,Rat.natCast_nonneg,Rat.natCast_le_natCast.mpr below,?_⟩
  have close : C ≤ b + b/resolution := by
    rw [value,tick] at above
    unfold b
    omega
  have step := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.mul_div_le b resolution))
    (Rat.le_of_lt parameters_valid.etaLo)
  rw [Rat.natCast_mul,Rat.mul_comm (resolution:Rat),Rat.mul_assoc,resolution_eta,
    Rat.mul_one] at step
  have le := Rat.natCast_le_natCast.mpr close
  rw [Rat.natCast_add] at le
  grind

def keys (n s : Nat) : List Driver.Key :=
  (guesses s).flatMap fun B => (Driver.tuples n Driver.limit).map (Prod.mk B)

theorem included {s n : Nat} {B : Rat} {A : List Nat}
    (hb : B ∈ guesses s) (few : A.length ≤ Driver.limit)
    (valid : ∀ v ∈ A, v < n) : (B,A) ∈ keys n s :=
  List.mem_flatMap.mpr ⟨B,hb,List.mem_map.mpr ⟨A,Driver.tuples_cover A few valid,rfl⟩⟩

end KMST.IntegerCosts
