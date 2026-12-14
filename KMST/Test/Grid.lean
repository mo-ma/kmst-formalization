import KMST.Test.Level

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Residue classes delete one logarithmic cell every p cells. -/
namespace KMST.Test
open Growth PrizeFlow

def gridCap (p : Nat) := (4*resolution) * radixNat^(p-1)

def interval (n p z : Nat) : Slot :=
  ⟨level n p z,level n p (z+(p-1)),gridCap p⟩

def grid (n p t : Nat) :=
  (List.range (topIndex n p / p + 1)).map fun k => interval n p (t+p*k)

variable {n p t j : Nat}

theorem interval_valid (n z : Nat) (hp : 2 ≤ p) : (interval n p z).Valid := by
  refine ⟨level_pos _ _ _,?_,?_⟩
  · change level n p z < level n p (z+(p-1))
    have := level_lt n p z
    have := level_mono n p (show z+1 ≤ z+(p-1) by omega)
    grind
  · change 2 * (multiplier * level n p (z+(p-1))) ≤ (gridCap p : Rat) * level n p z
    have eq : (gridCap p : Rat) = (2*multiplier) * base ^ (p-1) := by
      rw [gridCap,Rat.natCast_mul,Rat.natCast_pow]
      have eq : ((4*resolution : Nat):Rat) = 2*multiplier := by
        rw [Rat.natCast_mul]
        change 4 * (resolution:Rat) = 2*(2*resolution)
        grind
      rw [eq]
      rfl
    rw [eq,level_add _ _ _ (p-1)]
    grind

theorem grid_valid (n t : Nat) (hp : 2 ≤ p) : ∀ a ∈ grid n p t, a.Valid := by
  intro a ha
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
  exact interval_valid _ _ hp

theorem grid_spaced (n t : Nat) (hp : 2 ≤ p) : Spaced (grid n p t) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_lt_range.imp
  intro k l hl
  change base * level n p (t+p*k+(p-1)) ≤ level n p (t+p*l)
  rw [← level_next]
  apply level_mono
  have le := Nat.mul_le_mul_left p hl
  rw [Nat.mul_succ] at le
  omega

theorem retained_cell (hp : 2 ≤ p) (ht : t < p) (low : p ≤ j) (high : j < topIndex n p)
    (keep : (j+1)%p ≠ t) :
    ∃ k ∈ List.range (topIndex n p / p + 1), t+p*k ≤ j ∧ j+1 ≤ t+p*k+(p-1) := by
  let k := (j-t)/p
  have eq : p*k+(j-t)%p = j-t := Nat.div_add_mod _ _
  have rem := Nat.mod_lt (j-t) (show 0 < p by omega)
  refine ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (show j-t ≤ topIndex n p by omega))),by omega,?_⟩
  by_cases last : j+1 = t+p*k+p
  · exfalso
    apply keep
    rw [last,Nat.add_mod_right, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
  omega

theorem grid_covers (n : Nat) (hp : 2 ≤ p) {h : Labels} {v : Nat}
    (lo : small n ≤ h v) (hi : h v < magnitude n) :
    ∃ miss, miss < p ∧ ∀ t < p, t ≠ miss → selected (grid n p t) h v = true := by
  obtain ⟨j,l,u,left,right⟩ := cell n p lo hi
  refine ⟨(j+1)%p,Nat.mod_lt _ (by omega),?_⟩
  intro t ht away
  obtain ⟨k,mem,before,after⟩ := retained_cell hp ht l u (Ne.symm away)
  apply List.any_eq_true.mpr
  refine ⟨_,List.mem_map.mpr ⟨k,mem,rfl⟩,Slot.mem.mpr ⟨Rat.le_trans (level_mono _ _ before) left,?_⟩⟩
  exact (show ∀ a b c : Rat, a < b → b ≤ c → a < c by intros;grind)
    _ _ _ right (level_mono _ _ after)

theorem grid_size (n p t : Nat) : (grid n p t).length ≤ p + 3*n + 2 := by
  rw [grid,List.length_map,List.length_range]
  have le := Nat.div_le_self (topIndex n p) p
  unfold topIndex at *
  omega

end KMST.Test
