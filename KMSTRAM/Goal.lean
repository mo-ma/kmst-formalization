import KMST.Driver
import WordRAM.Model

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Machine-level statement of the approximation theorem and an alternative
plan-based refinement contract. The main proof uses the direct compiler bound. -/
namespace KMST.Machine
open WordRAM Driver

def SolvesAt (R : Rat) (p : Program) (c K e : Nat) (G : Graph) (k : Nat) : Prop :=
  let input := G.encode k
  ∀ ω : Nat → Bool, ∃ out : Tree, ∃ t : Nat,
    RunsTo (wordSize c input) p input ω out.encode t ∧
    t ≤ envelope K e (bits input) ∧ Feasible G k out ∧
    ∀ u, Feasible G k u → out.cost ≤ R * u.cost

/-- One program and one polynomial for a specified rational ratio. -/
def ClaimAt (R : Rat) : Prop :=
  ∃ p : Program, ∃ c K e : Nat, 0 < c ∧ p.IsDeterministic ∧
    ∀ G : Graph, ∀ k : Nat, Connected G → 0 < k → k ≤ G.n → SolvesAt R p c K e G k

abbrev Solves := SolvesAt target
def Claim194281 := ClaimAt (194281/100000)

/-- Per-input proof obligations. The fixed program receives only the
encoded graph and quota. The plan and certificates are ghost data.
All overhead, such as generating keys, wide arithmetic, candidate
selection and returning the output, must fit the total step budget. -/
def Refines (p : Program) (c K e : Nat) : Prop :=
  ∀ G : Graph, ∀ k : Nat, Connected G → 0 < k → k ≤ G.n →
    let input := G.encode k
    let N := bits input
    let xs := keys G.n N limit
    ∃ P : Plan, Correct P G k limit ∧
      P.setup ≤ envelope K e N ∧
      (∀ a ∈ xs, (P.eval a).steps ≤ envelope K e N) ∧
      ∀ ω : Nat → Bool, ∃ t : Nat,
        RunsTo (wordSize c input) p input ω (P.answer G k xs).encode t ∧ t ≤ P.work xs

theorem of_refinement {p : Program} {c K e : Nat}
    (hc : 0 < c) (det : p.IsDeterministic) (impl : Refines p c K e) :
    ClaimAt target := by
  refine ⟨p, c, (3*resolution+2)*K, limit+1+e, hc, det, ?_⟩
  intro G k conn pos cap
  obtain ⟨P, correct, setup, cost, run⟩ := impl G k conn pos cap
  intro ω
  obtain ⟨t, exec, time⟩ := run ω
  exact ⟨_, t, exec,
    Nat.le_trans time (P.time_bound (vertices_le_bits conn k) setup cost),
    Plan.approx conn pos cap correct⟩

/-- An end-to-end program for the k = 1 base case. The output is vertex 0. -/
def singleton : Program := ⟨[.seq (.store (.const 0) (.const 0)) (.ret (.const 1))]⟩

theorem singleton_det : singleton.IsDeterministic := by
  intro s hs
  simp only [singleton, List.mem_singleton] at hs
  subst s
  simp [Stmt.NoRand]

theorem singleton_runs (input : List Nat) (ω : Nat → Bool) {w : Nat}
    (hw : 1 < 2^w) (fits : input.length < 2^w) :
    RunsTo w singleton input ω [0] 8 := by
  have hz : 0 < 2^w := by omega
  refine ⟨3, ?_⟩
  simp [run, singleton, exec, evalArgs, argsSize, Expr.eval, Expr.size, fits, hw, hz]

theorem singleton_correct (G : Graph) (hn : 1 ≤ G.n)
    (fits : (G.encode 1).length < 2 ^ wordSize 1 (G.encode 1)) :
    Solves singleton 1 8 0 G 1 := by
  intro ω
  have hlen := encoding_length G 1
  have hw : 1 < 2 ^ wordSize 1 (G.encode 1) := by omega
  refine ⟨⟨[0], []⟩, 8, singleton_runs _ ω hw fits, by simp [envelope], ?_⟩
  refine ⟨⟨.start hn, rfl⟩, ?_⟩
  intro s _
  exact Rat.mul_nonneg target_nn s.nonneg

end KMST.Machine
