import KMST.Bit.Scaled
import KMST.Bit.Search
import KMST.PrizeFlow.Comparison

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

/-! Carry the common integer scale through the actual decisions of
ordinary growth, including a run which stops before using its fuel. -/
namespace KMST.Bit
open Growth Param

variable {i : Input} {p u : Search.Form} {h : Param.History}
  {D B n N : Nat} {x : Rat}

theorem final_room (r : Room i p u h D B) (le : D ≤ B) (n : Nat) (x : Rat) :
    ∃ d b, d ≤ b ∧ b ≤ B * span i.G.n ^ n ∧
      Room i p u (follow i p x n h).out d b := by
  have base (B n : Nat) : B ≤ B * span i.G.n ^ n :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by decide)))
  induction n generalizing h D B with
  | zero => exact ⟨_,_,le,base _ _,r⟩
  | succ n ih =>
    rw [follow]
    cases hit : winner i p x h with
    | none => exact ⟨_,_,le,base _ _,r⟩
    | some a =>
      have cap : D*2 ≤ B*span i.G.n := by have := room_large B i.G.n;omega
      obtain ⟨d,b,db,bnd,later⟩ := ih (r.fire_room hit) cap
      rw [Nat.pow_succ,Nat.mul_comm (span _ ^ _),← Nat.mul_assoc]
      exact ⟨d,b,db,bnd,later⟩

def ordinaryBits (i : Input) :=
  Search.bits (precision i (.constant i.price) (.constant 0)) i.G.n

theorem ordinary_grid (i : Input) :
    ∃ D, 0 < D ∧ D ≤ 2^ordinaryBits i ∧
      (∀ e ∈ i.G.edges, On D (ordinaryBits i) e.weight) ∧
      ∀ q, On D (ordinaryBits i) (mass (run i).trace q) := by
  let p := Search.Form.constant i.price
  let u := Search.Form.constant 0
  let m := precision i p u
  obtain ⟨d,b,le,bound,r⟩ := final_room (input_room i p u)
    (common_size (data i p u)).2.1 (2*i.G.n) 0
  have high : b ≤ 2^ordinaryBits i := by
    apply Nat.le_trans bound
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (show 0 < span i.G.n from Nat.pow_pos (by decide)) (Nat.le_succ _))) (bits_bound m i.G.n)
  refine ⟨_,r.pos,Nat.le_trans le high,fun _ he => (r.cost _ he).mono high,?_⟩
  intro q
  have pos : 0 ≤ p.eval 0 := by rw [Search.eval_constant];exact i.priceNonneg
  have eq : point i p 0 = i := by simp [point,p,Search.eval_constant,i.priceNonneg]
  have runEq := at_sample i pos
  rw [eq] at runEq
  rw [← runEq]
  change On d _ (mass (realize (record i p 0).out.trace 0) q)
  rw [← amount_eval,Search.Form.eval,Rat.mul_zero,Rat.add_zero]
  exact (r.masses q).base.mono high

def initialBits (N : Nat) := Search.bits (movingBits N) N + (storage prices.coeff)

theorem initial_poly : Poly initialBits :=
  ((Poly.fixed 100).mul (((moving_poly.add Poly.input).add (Poly.fixed 1)).pow 2)).add
    (Poly.fixed (storage prices.coeff))

theorem init_scale (src : Source N i) (price : Small (priceBits N) i.price) :
    ∃ d, 0 < d ∧ d ≤ 2^initialBits N ∧
      (∀ e ∈ i.G.edges, On d (initialBits N) e.weight) ∧
      ∀ v, On d (initialBits N) (PrizeFlow.prize i v) := by
  let g : Moving.Segment := ⟨i,[],[]⟩
  have prec : precision i (.constant i.price) (.constant 0) ≤ movingBits N :=
    moving_size (g := g) src (prior_price price)
  have le : ordinaryBits i ≤ Search.bits (movingBits N) N :=
    Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add prec src.vertices) 1) _)
  have factor : Small (storage prices.coeff) prices.coeff := stored _
  obtain ⟨d,pos,bd,es,charges⟩ := ordinary_grid i
  let v := prices.coeff
  have step : ordinaryBits i + (storage prices.coeff) ≤ initialBits N := Nat.add_le_add_right le _
  refine ⟨d*v.den,Nat.mul_pos pos v.den_pos,?_,fun e he =>
    ((es e he).widen factor.2).mono step,?_⟩
  · refine Nat.le_trans (Nat.mul_le_mul bd factor.2) ?_
    rw [← Nat.pow_add];exact Nat.pow_le_pow_right (by decide) step
  intro a
  rw [PrizeFlow.prize,Rat.mul_comm]
  exact ((charges _).mul (On.self factor)).mono step

end KMST.Bit
