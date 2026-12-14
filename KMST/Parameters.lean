import Std

/-! Parameters for the main theorem and the §8.2 numerical specialization.
All divisions in the approximation analysis are over Rat. -/
namespace KMST

structure Parameters where
  alpha : Rat
  xi : Rat
  eta : Rat

namespace Parameters
def beta (p : Parameters) := 1 - p.alpha / 2
def gamma (p : Parameters) := p.alpha - 4 * p.xi
def kappa (p : Parameters) := p.beta * (1 - 1 / p.gamma)
def d (p : Parameters) := p.kappa / 3
def ratio (p : Parameters) := 2 - 2 * p.d + 20 * p.eta

structure Valid (p : Parameters) : Prop where
  alphaLo : 1 < p.alpha
  alphaHi : p.alpha < 2
  xiLo : 0 < p.xi
  xiHi : p.xi < (p.alpha - 1) / 4
  etaLo : 0 < p.eta
  etaHi : p.eta < p.d / 10
  kLo : 0 < p.kappa
  kHi : p.kappa < 1 / 2

variable {p : Parameters}

theorem Valid.gamma_gt_one (v : p.Valid) : 1 < p.gamma := by
  have := v.xiHi
  unfold gamma
  grind

theorem Valid.beta_bounds (v : p.Valid) : 0 ≤ p.beta ∧ p.beta ≤ 1 := by
  have := v.alphaLo
  have := v.alphaHi
  unfold beta
  grind

theorem Valid.small (v : p.Valid) : 0 ≤ p.d ∧ p.d ≤ 1 ∧ 0 ≤ p.eta ∧ p.eta ≤ 1 := by
  have hlo := v.kLo
  have hhi := v.kHi
  have he := v.etaLo
  have hs := v.etaHi
  unfold d at *
  grind

end Parameters

/-- All constants are chosen before the input graph. The two small
parameters are reciprocals of a common natural number. -/
class Tuning where
  spec : Parameters
  goal : Rat
  scale : Nat
  valid : spec.Valid
  unit : (scale : Rat) * spec.eta = 1
  same : spec.xi = spec.eta
  large : 2 ≤ scale
  lower : 1 ≤ goal
  upper : spec.ratio < goal

abbrev numerical : Tuning where
  spec := ⟨7071 / 5000, 1 / 100000000, 1 / 100000000⟩
  goal := 194281 / 100000
  scale := 100000000
  valid := by constructor <;> decide +kernel
  unit := by decide +kernel
  same := rfl
  large := by decide
  lower := by decide +kernel
  upper := by decide +kernel

section
variable [tuning : Tuning]

def explicit := tuning.spec
def target := tuning.goal
def resolution := tuning.scale
def radixNat := 10000 * resolution * resolution
def shiftsCount := 10 * resolution

theorem parameters_valid : explicit.Valid := tuning.valid
theorem ratio_lt_target : explicit.ratio < target := tuning.upper
theorem target_ge : 1 ≤ target := tuning.lower
theorem target_nn : 0 ≤ target := Rat.le_trans (by decide) target_ge
theorem resolution_ge : 2 ≤ resolution := tuning.large
theorem resolution_rat : (2:Rat) ≤ resolution :=
  Rat.natCast_le_natCast.mpr resolution_ge
theorem resolution_eta : (resolution:Rat) * explicit.eta = 1 := tuning.unit
theorem resolution_xi : (resolution:Rat) * explicit.xi = 1 := by
  change (resolution:Rat) * tuning.spec.xi = 1
  rw [tuning.same]
  exact resolution_eta

theorem radix_ge : 2 ≤ (radixNat:Rat) := by
  have lo := resolution_rat
  have step := Rat.mul_le_mul_of_nonneg_right lo (Rat.natCast_nonneg (a := resolution))
  rw [radixNat,Rat.natCast_mul,Rat.natCast_mul]
  change 2 ≤ 10000 * (resolution:Rat) * resolution
  grind

theorem radix_margin : explicit.xi * (radixNat:Rat) = 10000 * resolution := by
  rw [radixNat,Rat.natCast_mul,Rat.natCast_mul]
  have := resolution_xi
  change explicit.xi * (10000 * (resolution:Rat) * resolution) = _
  rw [show explicit.xi * (10000 * (resolution:Rat) * resolution) =
    10000 * resolution * ((resolution:Rat) * explicit.xi) by grind,resolution_xi,Rat.mul_one]

theorem shifts_eq : (shiftsCount:Rat) = 10 * resolution := by
  rw [shiftsCount,Rat.natCast_mul];rfl

theorem shifts_ge : 2 ≤ shiftsCount := by
  have := resolution_ge
  unfold shiftsCount
  omega

end

section
local instance : Tuning := numerical

theorem parameter_values :
    explicit.beta = 2929 / 10000 ∧ explicit.gamma = 35354999 / 25000000 ∧
    explicit.kappa = 30329792071 / 353549990000 ∧
    explicit.kappa > 85786 / 1000000 := by decide +kernel

theorem exact_ratio :
    explicit.ratio = 1030320283993997 / 530324985000000 := by decide +kernel

end

end KMST
