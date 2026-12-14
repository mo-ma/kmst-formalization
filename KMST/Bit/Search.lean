import KMST.Bit.Poly
import KMST.Bit.Moving

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Construct uniform constants for the parameter searches. -/
namespace KMST.Bit
open Poly

theorem metric_poly : Poly metricBits := (input.add (fixed 1)).mul input

theorem guess_poly : Poly guessBits :=
  (fixed 4).mul ((fixed priceStepBits).mul ((fixed resolution).mul input))

theorem first_poly : Poly firstBits :=
  ((input.pow 2).add (fixed 4)).mul
    ((fixed 2).mul ((((fixed factorBits).add guess_poly).add metric_poly).add (fixed 1)))

theorem rounds_poly {f : Nat → Nat} (p : Poly f) :
    Poly (fun n => Search.rounds (f n) n) :=
  ((fixed 2).mul ((fixed 100).mul (((p.add input).add (fixed 1)).pow 2))).add (fixed 1)

theorem first_rounds_poly : Poly firstRounds := rounds_poly first_poly

theorem price_poly : Poly priceBits := first_rounds_poly.add ((fixed factorBits).add guess_poly)

theorem coeff_poly : Poly coeff :=
  (((fixed (factorBits+1)).add guess_poly).add price_poly).add metric_poly

theorem system_poly {f g : Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly (fun n => systemBits (f n) (g n)) :=
  (b.add (fixed 4)).mul ((fixed 2).mul (a.add (fixed 1)))

theorem second_poly : Poly secondBits :=
  let p := system_poly coeff_poly ((input.pow 2).add (input.pow 2))
  p.add p

theorem second_rounds_poly : Poly secondRounds := rounds_poly second_poly

theorem second_price_poly : Poly secondPrice :=
  (price_poly.add (coeff_poly.add second_rounds_poly)).add (fixed 1)

theorem moving_poly : Poly movingBits :=
  system_poly (metric_poly.add second_price_poly) (input.pow 2)

theorem moving_rounds_poly : Poly movingRounds := rounds_poly moving_poly

theorem rows_poly : Poly rowLimit :=
  let m := ((input.pow 2).add (input.pow 2)).add input
  (fixed 4).mul ((((fixed 2).mul input).mul (m.add (m.pow 2))).add (fixed 1))

def searchBound (n : Nat) :=
  firstRounds n + secondRounds n + movingRounds n + rowLimit n + priceBits n +
    secondPrice n + metricBits n

theorem search_poly : Poly searchBound :=
  (((((first_rounds_poly.add second_rounds_poly).add moving_rounds_poly).add rows_poly).add
    price_poly).add second_price_poly).add metric_poly

open Driver Growth Param

/-- Uniform query, comparison-row and output-precision bounds for
the search stages at any outer key. This does not charge the work
of each query. -/
theorem search_controls :
    ∃ K e, ∀ (G : Graph) (k d : Nat) (B : Rat) (A R : List Nat) (i : Input),
      Connected G → (B,A) ∈ keys G.n (bits (G.encode k)) d →
      Metric.Region G R → i.G = Metric.closure G R →
      let M := envelope K e (bits (G.encode k))
      Search.rounds (First.digitsFor i B) i.G.n ≤ M ∧
      (∀ y, (First.constraintsAt i B k y).length ≤ M) ∧
      ∀ z x, First.sweep i B k = .purchase z x →
      let u := point i (First.priceLine B) z
      Small M u.price ∧ Small M x ∧ Small M z ∧
      ∀ H : Tree,
      let j := Second.boughtGraph u B H
      let q := Second.bracket u j B k
      let w := Second.boundary u j B k q
      let v := point u (Second.line u.price B) w
      q.calls ≤ M ∧ Small M w ∧ Small M v.price ∧
      (∀ y, (Second.system u j B k y).length ≤ M) ∧
      ∀ g : Moving.Segment, g.input = u ∨ g.input = v →
      let r := Moving.bracket g k
      let fee := (Moving.boundary g r).1
      r.calls ≤ M ∧ Small M fee ∧
      (∀ y, (Moving.system g y).length ≤ M) ∧
      ∀ f ∈ (g.atFee fee).G.edges, Small M f.weight := by
  obtain ⟨K,e,bound⟩ := search_poly
  refine ⟨K,e,?_⟩
  intro G k d B A R i conn mem reg eq M
  let N := bits (G.encode k)
  have cap : searchBound N ≤ M := bound _
  unfold searchBound at cap
  have first : firstRounds N ≤ M := by omega
  have rows : rowLimit N ≤ M := by omega
  obtain ⟨sz,num⟩ := first_input conn mem reg eq
  have src : Source N i := closure_source k conn reg eq
  refine ⟨Nat.le_trans (rounds_mono sz num) first,?_,?_⟩
  · intro y
    exact Nat.le_trans (row_cap (i := i) num (Nat.le_trans src.length (Nat.le_add_right _ _))
      (First.priceLine B) (First.cutoff B) k y) (Nat.le_trans (Nat.div_le_self _ _) rows)
  intro z x hit u
  obtain ⟨s,p,a,b⟩ := purchase_input conn mem reg eq hit
  have su : Source N u := s
  have pr : Small (priceBits N) u.price := p
  refine ⟨pr.mono (by omega),b.mono first,a.mono first,?_⟩
  intro H j q w v
  obtain ⟨calls,_,_,pay,price⟩ := second_search su pr (guess mem) H k
  have next : secondRounds N ≤ M := by omega
  refine ⟨Nat.le_trans calls next,pay.mono next,price.mono (by omega),
    fun y => Nat.le_trans (second_rows su H B k y) rows,?_⟩
  intro g either r fee
  have ok : Source N g.input ∧ Small (secondPrice N) g.input.price := by
    rcases either with eq|eq <;> rw [eq]
    · exact ⟨su,prior_price pr⟩
    exact ⟨su.reprice _ _,price⟩
  obtain ⟨count,_,_,amt,priceEdge⟩ := moving_search ok.1 ok.2 k
  have moves : movingRounds N ≤ M := by omega
  have area : movingRounds N + metricBits N ≤ M := by omega
  exact ⟨Nat.le_trans count moves,amt.mono moves,
    fun y => Nat.le_trans (moving_rows ok.1 y) rows,
    fun _ hf => (priceEdge _ hf).mono area⟩

end KMST.Bit
