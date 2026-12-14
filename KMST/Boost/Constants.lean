import KMST.Parameters

/-! Appendix B. All costs after normalization
are expressed in units of (1+η) times the guessed cost. -/
namespace KMST.Boost
set_option autoImplicit false

def η : Rat := 1/100000000
def κ₀ : Rat := 857863/10000000
def d : Rat := 3432512/100000000
def a : Rat := 1-d
def g : Rat := κ₀-d
def Δ : Rat := 3*d-κ₀
def target : Rat := 193135/100000
def halfLimit : Rat := a+6*η+η*η
def θ : Rat := 81592/100000
def A₀ : Rat := 1-θ
def B₀ : Rat := 15871/10000
def e₀ : Rat := 1/10000000
def σ : Rat := 13864/10000
def top : Rat := 6/100
def tol : Rat := 1/1000000000
def c : Rat := 1262/10000
def G (z : Rat) := g - 11*z/10
def W (z : Rat) := 2*d - 2*z
def raw (j : Rat) := (A₀*j-2*d-e₀)/(84765/100000)
def N (j : Rat) := max 0 (raw j)
def K (j z : Rat) := j-c+G z
def D (j z : Rat) := G z*j-c*c/4
def R (j : Rat) := a-j
def S (j z t : Rat) := G z + t * R j

theorem purchase_slack :
    (1+η)*(1-numerical.spec.kappa)+η*η/2 < 1-κ₀ := by decide +kernel

theorem prediction_constant : (1+(3/2)*(σ/2))/(1+3/2) = θ := by decide +kernel

theorem factor : (1+η)*(2*halfLimit) < target := by decide +kernel

theorem rounds : top / 2^26 ≤ tol := by decide +kernel

theorem normalize {B C cost : Rat} (positive : 0 < B) (lo : B ≤ C)
    (paid : cost ≤ (1+η)*B*(2*halfLimit)) :
    100000*cost ≤ 193135*C := by
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt factor) (Rat.le_of_lt positive)
  rw [Rat.mul_assoc, Rat.mul_comm B, ← Rat.mul_assoc] at paid
  have le := Rat.le_trans (Rat.le_trans paid h)
    (Rat.mul_le_mul_of_nonneg_left lo (by decide +kernel : 0 ≤ target))
  have price := Rat.mul_le_mul_of_nonneg_left le (by decide +kernel : (0:Rat) ≤ 100000)
  rw [← Rat.mul_assoc,show 100000*target = 193135 by decide +kernel] at price
  exact price

structure Range (j z : Rat) : Prop where
  jlo : 0 ≤ j
  jhi : j < a
  zlo : 0 ≤ z
  zhi : z < 18/1000

end KMST.Boost
