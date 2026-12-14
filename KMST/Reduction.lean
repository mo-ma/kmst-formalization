import KMST.Accounts
import KMST.Growth.Carry

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! §7. One purchase. The correct guess is used only in the analysis.
'budget' measures half the allowed cost, before the moving piece and interpolation. -/
namespace KMST

def threshold (p : Parameters) (B : Rat) := (1 - p.d) * B
def budget (p : Parameters) (C : Rat) := (1 - p.d + 5 * p.eta) * C
def h (p : Parameters) (B : Rat) := p.eta * B
def rho (p : Parameters) (B : Rat) := p.eta * h p B

structure Guess (p : Parameters) (B C : Rat) : Prop where
  nonneg : 0 ≤ B
  below : B ≤ C
  above : C ≤ (1 + p.eta) * B

variable {p : Parameters} {B C L M W H Z : Rat}

theorem Guess.errors (g : Guess p B C) (v : p.Valid) :
    0 ≤ rho p B ∧ rho p B ≤ h p B ∧ 0 ≤ h p B ∧ h p B ≤ p.eta * C := by
  obtain ⟨_, _, he, he'⟩ := v.small
  have hn : 0 ≤ h p B := Rat.mul_nonneg he g.nonneg
  have hu := Rat.mul_le_mul_of_nonneg_right he' hn
  have := Rat.mul_nonneg he hn
  have := Rat.mul_le_mul_of_nonneg_left g.below he
  unfold rho
  grind [h]

theorem Guess.slack (g : Guess p B C) (v : p.Valid) (hl : threshold p B ≤ L) :
    C - L ≤ (p.d + p.eta) * C := by
  obtain ⟨hd, _, he, _⟩ := v.small
  have h₁ := Rat.mul_le_mul_of_nonneg_left g.below hd
  have h₂ := Rat.mul_le_mul_of_nonneg_left g.below he
  have := g.above
  unfold threshold at hl
  grind

theorem Guess.empty (g : Guess p B C) (v : p.Valid) (hl : L ≤ threshold p B) :
    L ≤ budget p C := by
  obtain ⟨_, hd, he, _⟩ := v.small
  have h₁ := Rat.mul_le_mul_of_nonneg_left g.below (show 0 ≤ 1 - p.d by grind)
  have h₂ := Rat.mul_nonneg he (Rat.le_trans g.nonneg g.below)
  unfold threshold at hl
  unfold budget
  grind

/-- Data at the starting price μ. M is the ordinary lower bound there.
The comparison prize comes from w_μ(O), not from the unknown cost C. -/
structure Purchase (p : Parameters) (B C M W H : Rat) where
  wO : Rat
  start : threshold p B ≤ M
  lower : M ≤ C
  assigns : M ≤ wO
  prizes : 0 ≤ W
  comparison : H ≤ 2 * ((1-p.eta)*W - (1-p.eta)*wO + (1-p.kappa)*C)

theorem Purchase.half (a : Purchase p B C M W H) (v : p.Valid) :
    H / 2 ≤ (1 - p.eta) * (W - M) + (1 - p.kappa) * C := by
  have := a.comparison
  have he := v.small
  have := Rat.mul_le_mul_of_nonneg_left a.assigns (show 0 ≤ 1 - p.eta by grind)
  grind

/-- Absorb the linking premium. The potentially unbounded W has a
nonpositive coefficient after the purchase is multiplied by 1 + η. -/
theorem Purchase.premium (a : Purchase p B C M W H) (v : p.Valid)
    (hc : 0 ≤ C) :
    (1 + p.eta) * H / 2 ≤ W - M + (1 - p.kappa) * C + 2 * p.eta * C := by
  obtain ⟨_, _, he, he'⟩ := v.small
  have h₁ := Rat.mul_le_mul_of_nonneg_left (a.half v) (show 0 ≤ 1 + p.eta by grind)
  have h₂ := Rat.mul_nonneg (Rat.mul_nonneg he he) a.prizes
  have h₃ := Rat.mul_le_mul_of_nonneg_left a.lower (Rat.mul_nonneg he he)
  have h₄ := Rat.mul_le_mul_of_nonneg_right he' (Rat.mul_nonneg he hc)
  have h₅ := Rat.mul_nonneg (Rat.le_of_lt v.kLo) (Rat.mul_nonneg he hc)
  grind

theorem Purchase.full (a : Purchase p B C M W H) (g : Guess p B C) (v : p.Valid)
    (later : threshold p B ≤ L) (carry : L - Z ≤ C + (C - L) - W)
    {bill : Rat} (hb : bill ≤ (1 + p.eta) * H + rho p B) :
    L - Z + bill / 2 ≤ budget p C := by
  have h₁ := a.premium v (Rat.le_trans g.nonneg g.below)
  have h₃ := g.slack v a.start
  have h₄ := g.slack v later
  have h₅ := g.errors v
  unfold budget Parameters.d at *
  grind

open Piece Growth

/-- A single object relates the starting run to the later piece assignment. -/
structure Later (p : Parameters) (B C L : Rat) (xs : List Piece) where
  input : Input
  mu : Rat
  pos : 0 ≤ mu
  ordered : mu ≤ input.price
  k : Nat
  opt : Tree
  tree : Feasible input.G k opt
  fixed : input.fixed ⊆ opt.vertices
  skeleton : Skeleton input opt.edges
  cost : opt.cost = C
  X : List Nat
  H : Rat
  start : threshold p B ≤ Growth.lower (reprice input mu pos) (run (reprice input mu pos)).trace k
  comparison : H ≤ 2 * ((1-p.eta) *
    mass (run (reprice input mu pos)).trace (assigned input X) -
    (1-p.eta) * mass (run (reprice input mu pos)).trace (assigned input opt.vertices) +
    (1-p.kappa)*C)
  laterValue : Growth.lower input (run input).trace k = L
  credits : mass (run input).trace (discount input X) = total credit xs
  split : Split xs H (h p B) (rho p B)
  enough : threshold p B ≤ L

variable {xs pre : List Piece}

theorem Later.all (a : Later p B C L xs) (g : Guess p B C) (v : p.Valid) :
    L - total credit xs + total bill xs / 2 ≤ budget p C := by
  let early := reprice a.input a.mu a.pos
  have bounds := run_lower (i := early) a.tree a.fixed
  have start : threshold p B ≤ Growth.lower early (run early).trace a.k := a.start
  have hC := Rat.le_trans bounds.1 (Rat.le_trans bounds.2.1 bounds.2.2)
  rw [a.cost] at hC
  let purchase : Purchase p B C (Growth.lower early (run early).trace a.k)
      (mass (run early).trace (assigned a.input a.X)) a.H :=
    ⟨_,start,hC,bounds.1,mass_nonneg (run_spec early).1.dual.positive _,a.comparison⟩
  have carry := Growth.transport a.tree a.fixed a.skeleton a.X a.pos a.ordered
  dsimp only at carry
  rw [a.laterValue, a.credits, a.cost] at carry
  exact purchase.full g v a.enough carry (a.split.bill_bound (Rat.le_of_lt v.etaLo))

theorem Later.partialCost (a : Later p B C L xs) (g : Guess p B C) (v : p.Valid)
    (atThreshold : L = threshold p B) (hp : pre <+: order xs) :
    L - total credit pre + total bill pre / 2 ≤ budget p C := by
  have h₁ := a.all g v
  have h₂ := g.empty v (show L ≤ threshold p B by rw [atThreshold]; exact Rat.le_refl)
  have h₃ := prefix_gain hp
  rw [gain_eq, gain_eq] at h₃
  grind

/-- The three possible exits of the search. The last inequality in each
constructor is the extra-edge comparison for that augmented run. -/
inductive Exit (p : Parameters) (B C L aug paid : Rat) : Prop where
  | empty (low : L ≤ threshold p B) (same : aug = L) (free : paid = 0)
  | full {pieces : List Piece} (a : Later p B C L pieces)
      (hit : aug ≤ L - total credit pieces) (billPaid : paid ≤ total bill pieces)
  | switching {pieces done : List Piece} {x : Piece} (a : Later p B C L pieces)
      (eq : L = threshold p B) (hp : done ++ [x] <+: order pieces)
      (hit : aug ≤ L - total credit done) (billPaid : paid ≤ total bill done + x.bill)

theorem Exit.bound {aug paid : Rat} (e : Exit p B C L aug paid)
    (g : Guess p B C) (v : p.Valid) :
    2 * aug + paid ≤ 2 * budget p C + 3 * h p B + rho p B := by
  have := g.errors v
  cases e with
  | empty low same free => have := g.empty v low; grind
  | full a hit billPaid => have := a.all g v; grind
  | @switching pieces done x a eq hp hit billPaid =>
    have h₁ := a.partialCost g v eq ((List.prefix_append done [x]).trans hp)
    have hx : x ∈ order pieces := hp.mem (by simp)
    have h₂ := a.split.moving ((order_perm pieces).mem_iff.mp hx)
    grind

/-- Conditional one-purchase reduction. Interpolation supplies the augmented
tree. Replacing paid paths, expanding the metric and trimming give 'restore'. -/
theorem reduction {aug paid metric out : Rat} (v : p.Valid) (g : Guess p B C)
    (e : Exit p B C L aug paid) (interpolate : metric ≤ 2 * aug + 2 * rho p B)
    (restore : out ≤ metric + paid) : out ≤ p.ratio * C := by
  have := g.errors v
  have := e.bound g v
  unfold Parameters.ratio budget at *
  grind

theorem one_purchase_194281 {aug paid metric out : Rat} (g : Guess explicit B C)
    (e : Exit explicit B C L aug paid)
    (interpolate : metric ≤ 2 * aug + 2 * rho explicit B)
    (restore : out ≤ metric + paid) : out ≤ target * C :=
  Rat.le_trans (reduction parameters_valid g e interpolate restore)
    (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt ratio_lt_target)
      (Rat.le_trans g.nonneg g.below))

end KMST
