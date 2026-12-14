import KMST.IntegerCosts.Transfer
import KMST.PrizeFlow.Rooted

/-! Section 7. One purchase on the rounded metric. The successful guess
is an analysis witness and is never supplied to the algorithm. -/
namespace KMST.IntegerCosts
open Driver
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [knobs : Tuning]

/-- Reserve six units of η for transferring the solution to the input. -/
def rate : Rat := 2 - 2*explicit.d + 14*explicit.eta

theorem rate_spec : 0 ≤ rate ∧ rate < 2 ∧ rate + 1/(M:Rat) ≤ explicit.ratio := by
  have v := parameters_valid
  have := v.small
  have := v.etaHi
  have := v.etaLo
  have := rounding_budget
  unfold rate Parameters.ratio
  grind

theorem tight_bound {C out : Rat} (w : Witness C out) (nn : 0 ≤ C) :
    out ≤ rate*C := by
  cases w with
  | zero free => rw [free]; exact Rat.mul_nonneg rate_spec.1 nn
  | @fromRun B L aug paid metric g e interp restore =>
    obtain ⟨lo,_,hn,cap⟩ := g.errors parameters_valid
    have size := interp.bound lo
    have cost := e.bound g parameters_valid
    have small : 3*explicit.eta ≤ 1 := by
      have := parameters_valid.etaHi
      have := parameters_valid.small
      grind
    have err := Rat.mul_le_mul_of_nonneg_right small hn
    unfold budget rate rho at *
    grind

variable (oracle : Second.PrizeSolver)

/-- The same prize subroutine is called only on the purchase branch. -/
def plan (G : Graph) (k : Nat) : Plan :=
  Second.plan Moving.solve oracle G k 0 (fun _ => 0)

def core (G : Graph) (k : Nat) : Tree :=
  (plan oracle G k).answer G k (keys G.n (k-1))

theorem calls (G : Graph) (k : Nat) :
    (plan oracle G k).calls (keys G.n (k-1)) ≤ (keys G.n (k-1)).length := by
  rw [← Nat.mul_one (keys G.n (k-1)).length]
  apply charges_bound
  intro a _
  split <;> decide

theorem core_spec (cert : PrizeFlow.Satisfies oracle) {G : Graph} {k : Nat} {O : Tree}
    (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) (opt : Optimal G k O)
    (hit : ∃ B ∈ guesses (k-1), Guess explicit B O.cost) :
    Feasible G k (core oracle G k) ∧ (core oracle G k).cost ≤ rate*O.cost := by
  let P := plan oracle G k
  let xs := keys G.n (k-1)
  have correct : Driver.Correct P G k Driver.limit :=
    Second.plan_correct Moving.moves cert.wins G k 0 (fun _ => 0)
  obtain ⟨mem,best,_⟩ := choose_spec (Seed.initial G k)
    ((P.candidates G k xs).filter (checkTree G k))
  refine ⟨P.valid xs conn pos cap _ mem,?_⟩
  by_cases h : O.cost = 0
  · exact Rat.le_trans (best _ List.mem_cons_self)
      (tight_bound (.zero (Seed.zero pos opt.1 h)) O.nonneg)
  have hp : 0 < O.cost := by have := O.nonneg; grind
  obtain ⟨B,hb,g⟩ := hit
  obtain ⟨r,A,gg,small,room⟩ := good_guess (Metric.distances G conn) opt.1 hp g
  obtain ⟨u,eq,fu,cert⟩ := correct.original conn pos opt hp g gg small room
  have valid : ∀ v ∈ r::A, v < G.n := fun v hv => opt.1.tree.valid v (gg.2.1 hv)
  exact Rat.le_trans (best u (List.mem_cons_of_mem _ (List.mem_filter.mpr
    ⟨List.mem_filterMap.mpr ⟨(B,r::A),included hb small valid,eq⟩,checkTree_iff.mpr fu⟩)))
    (tight_bound cert O.nonneg)

/-- Zero bottleneck includes the k = 1 case. Round before metric closure.
All output edges carry their original weights. -/
def reduce (G : Graph) (k : Nat) : Tree :=
  let q := tau G k
  if q = 0 then anchor G k
  else restore G (k-1) q (core oracle (rounded G (k-1) q) k)

theorem approximation (cert : PrizeFlow.Satisfies oracle) {G : Graph} {k : Nat}
    (c : Connected G) (p : 0 < k) (b : k ≤ G.n) :
    Feasible G k (reduce oracle G k) ∧
      ∀ u, Feasible G k u → (reduce oracle G k).cost ≤ explicit.ratio*u.cost := by
  obtain ⟨a,all⟩ := threshold c p b
  simp only [reduce]
  split
  · rename_i h
    refine ⟨a,fun u _ => ?_⟩
    rw [zero (t := anchor G k) h]
    have nonneg : 0 ≤ explicit.ratio := by
      have := parameters_valid.small
      unfold Parameters.ratio
      grind
    exact Rat.mul_nonneg nonneg u.nonneg
  · rename_i h
    have pos : 0 < tau G k := by
      have nn : 0 ≤ tau G k := (peak_spec (anchor G k)).1
      grind
    have d : Scale G k (k-1) (tau G k) :=
      ⟨rfl,positive_size a pos,pos,a,rfl,all⟩
    let H := rounded G (k-1) (tau G k)
    have conn : Connected H := connected _ _ c
    obtain ⟨O,opt⟩ := exists_optimal conn p (show k ≤ H.n from b)
    obtain ⟨good,paid⟩ := core_spec oracle cert conn p b opt (d.hit opt)
    refine ⟨(restored good).1,fun u fu => ?_⟩
    exact Rat.le_trans (d.transfer rate_spec.1 rate_spec.2.1 opt good paid u fu)
      (Rat.mul_le_mul_of_nonneg_right rate_spec.2.2 u.nonneg)

def solve := reduce (PrizeFlow.solve Test.metricTest)

end KMST.IntegerCosts
