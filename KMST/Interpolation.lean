import KMST.Pieces

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! §4.4. Integration of the active-degree and exposed-payment bounds.
The finite events must still be obtained by the graph interpolation algorithm. -/
namespace KMST

/-- A sequence of insertions or deletions changing size by at most one. -/
inductive UnitChanges : Nat → List Nat → Nat → Prop where
  | stop (a : Nat) : UnitChanges a [] a
  | step {a b c : Nat} {rest : List Nat} (up : b ≤ a+1) (down : a ≤ b+1)
      (next : UnitChanges b rest c) : UnitChanges a (b::rest) c

theorem UnitChanges.hit {a b k : Nat} {rest : List Nat} (path : UnitChanges a rest b)
    (straddle : (a ≤ k ∧ k ≤ b) ∨ (b ≤ k ∧ k ≤ a)) : k ∈ a :: rest := by
  induction path with
  | stop a =>
    have : a = k := by omega
    simp [this]
  | @step a _ _ _ up down next ih =>
    rw [List.mem_cons]
    by_cases h : k = a
    · exact Or.inl h
    · exact Or.inr (ih (by omega))

/-- At a positive time interval, a is the number of nonroot active nodes
in the contracted tree, b the number of inactive nodes. One error is charged
to a temporary requirement and one to the last insertion or second
requirement. Each exposed payment has coefficient two on the same link. -/
structure Slice where
  dt : Rat
  a : Rat
  b : Rat
  activeDegree : Rat
  inactiveDegree : Rat
  temporary : Rat
  exceptional : Rat
  exposed : Rat
  linkRate : Rat
  nonneg : 0 ≤ dt
  tree : activeDegree + inactiveDegree = 2 * (a + b)
  leaves : 2*b - temporary - exceptional ≤ inactiveDegree
  link : exceptional + 2 * exposed ≤ linkRate

namespace Slice

def cost (s : Slice) := s.dt * s.activeDegree
def corrected (s : Slice) := s.dt * (s.a - s.exposed)
def firstError (s : Slice) := s.dt * s.temporary
def secondError (s : Slice) := s.dt * s.linkRate

theorem integrate (ss : List Slice) :
    total cost ss ≤ 2 * total corrected ss + total firstError ss + total secondError ss := by
  induction ss with
  | nil => simp only [total]; grind
  | cons s ss ih =>
    have h₁ := Rat.mul_le_mul_of_nonneg_left s.leaves s.nonneg
    have h₂ := Rat.mul_le_mul_of_nonneg_left s.link s.nonneg
    have h₃ := congrArg (s.dt * ·) s.tree
    simp only [total, cost, corrected, firstError, secondError]
    grind
end Slice

structure Interpolation (L tolerance length : Rat) where
  trace : List Slice
  tight : length ≤ total Slice.cost trace
  omitted : total Slice.corrected trace ≤ L
  temporary : total Slice.firstError trace ≤ tolerance
  direct : total Slice.secondError trace ≤ tolerance

theorem Interpolation.bound {L tolerance length : Rat} (s : Interpolation L tolerance length) :
    length ≤ 2 * L + 2 * tolerance := by
  have := Slice.integrate s.trace
  have := s.tight
  have := s.omitted
  have := s.temporary
  have := s.direct
  grind

/-- At zero price, a large enough ordinary tree can be trimmed directly. -/
inductive SizeCost (L tolerance length : Rat) : Prop where
  | transition (trace : Interpolation L tolerance length)
  | direct (ordinary : length ≤ 2 * L)

theorem SizeCost.bound {L tolerance length : Rat} (s : SizeCost L tolerance length)
    (ht : 0 ≤ tolerance) : length ≤ 2 * L + 2 * tolerance := by
  cases s with
  | transition tr => exact tr.bound
  | direct h => grind

end KMST
