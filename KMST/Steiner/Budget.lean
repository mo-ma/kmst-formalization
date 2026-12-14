import KMST.Steiner.Certificate
import KMST.Steiner.Start

namespace KMST.Steiner
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {G : Graph} {X : List Nat} {A B C : Net} {u v H t : Nat} {r : Request}

/-- Every iteration pays for its excess over the comparison bound. -/
theorem step_bound (conn : Connected G) (valid : X ⊆ List.range G.n) (root : u ∈ X)
    {J : Tree} (tree : Builds G J.vertices J.edges) (cover : X ⊆ J.vertices) (t : Nat) :
    rent G (walk G X u t) ≤ rho * J.cost +
      (↑G.n + 1) * (phi G (walk G X u t) - phi G (walk G X u (t+1))) := by
  have h := (walk_ok valid root t).1
  obtain ⟨nn,stable⟩ := progress G X (walk G X u t)
  exact Recovery.rent_bound conn valid root h.good h.cov (walk_order G X u t) nn stable tree cover

theorem amortize {f h : Nat → Rat} {c b s : Rat} (step : ∀ i, f i ≤ c + s * (h i - h (i+1)))
    (lower : ∀ i < t, b ≤ f i) :
    ↑t * (b - c) ≤ s * (h 0 - h t) := by
  induction t with
  | zero => simp [Rat.zero_mul,Rat.mul_zero,Rat.sub_self]
  | succ t ih =>
    have prev := ih (fun i hi => lower i (by omega))
    have lo := lower t (by omega)
    have := step t
    grind

/-- The iteration count uses the input sizes only, even when the optimum is zero. -/
def rounds (n k : Nat) := 50000 * (n+1) * (k+1)

theorem rounds_pos (n k : Nat) : 0 < rounds n k :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos n)) (Nat.succ_pos k)

theorem factor_bound {n k : Nat} {b c : Rat} (nn : 0 ≤ c)
    (h : ↑(rounds n k) * (b - rho * c) ≤ (↑n+1) * (↑k * c)) :
    b ≤ Boost.σ * c := by
  have cap : (↑n+1) * (↑k * c) ≤ ↑(rounds n k) * ((Boost.σ - rho) * c) := by
    rw [show Boost.σ - rho = (1:Rat)/50000 by decide +kernel]
    have := Rat.mul_nonneg (show (0:Rat) ≤ ↑n + 1 by grind) nn
    unfold rounds
    grind
  have diff := Rat.le_of_mul_le_mul_left (Rat.le_trans h cap) (cast_pos (rounds_pos n k))
  grind

theorem walk_bound (conn : Connected G) (valid : X ⊆ List.range G.n) (root : u ∈ X)
    {J : Tree} (tree : Builds G J.vertices J.edges) (cover : X ⊆ J.vertices)
    {b : Rat} (lower : ∀ i < rounds G.n X.length, b ≤ rent G (walk G X u i)) :
    b ≤ Boost.σ * J.cost := by
  have h := amortize (h := fun i => phi G (walk G X u i))
    (step_bound conn valid root tree cover) lower
  apply factor_bound (n := G.n) (k := X.length) J.nonneg
  apply Rat.le_trans h
  apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
  have pos := phi_nn G (walk G X u (rounds G.n X.length))
  change phi G (reprice G (star u X)) - phi G (walk G X u (rounds G.n X.length)) ≤ _
  rw [reprice_phi]
  have := star_bound conn root tree cover
  grind

end KMST.Steiner
