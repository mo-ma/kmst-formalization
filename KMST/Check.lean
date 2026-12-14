import KMST.Graph

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Check a candidate in its leaf insertion order before comparing its cost. -/
namespace KMST

def checkBuild (G : Graph) : List Nat → List Edge → Bool
  | [r], [] => decide (r < G.n)
  | v :: vs, e :: es =>
    decide (v = e.v ∧ e ∈ G.oriented ∧ e.u ∈ vs ∧ e.v ∉ vs) && checkBuild G vs es
  | _, _ => false

theorem Builds.check {G : Graph} {vs : List Nat} {es : List Edge}
    (b : Builds G vs es) : checkBuild G vs es = true := by
  induction b with
  | start hv => simp [checkBuild, hv]
  | attach _ he old fresh ih => simp [checkBuild, he, old, fresh, ih]

theorem of_checkBuild {G : Graph} {vs : List Nat} {es : List Edge}
    (ok : checkBuild G vs es = true) : Builds G vs es := by
  induction es generalizing vs with
  | nil =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      cases vs with
      | nil => exact .start (of_decide_eq_true ok)
      | cons => contradiction
  | cons e es ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [checkBuild, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨rfl, he, old, fresh⟩, prev⟩ := ok
      exact .attach (ih prev) he old fresh

def checkTree (G : Graph) (k : Nat) (s : Tree) :=
  decide (s.vertices.length = k) && checkBuild G s.vertices s.edges

theorem checkTree_iff {G : Graph} {k : Nat} {s : Tree} :
    checkTree G k s = true ↔ Feasible G k s := by
  rw [checkTree, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨of_checkBuild h.2,h.1⟩, fun h => ⟨h.quota,h.tree.check⟩⟩

end KMST
