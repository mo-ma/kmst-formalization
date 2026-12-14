import KMST.Boost.Weighted

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable [f : Funding] {i : Input} {T : Trace} {P Q : Tree} {s : Site} {es : List Edge}
    {xs ys : List Nat} {w : Nat}

def many (i : Input) (P : Tree) : Growth.Test := fun x =>
  meets i P.vertices x && decide (2 ≤ boundary x P.edges)

def surplus (i : Input) (P : Tree) :=
  mass (run i).trace (many i P)

omit f in
theorem crossing (built : Builds i.G P.vertices P.edges) (root : i.root ∈ P.vertices)
    (hit : meets i P.vertices s = true) : 0 < boundary s P.edges := by
  obtain ⟨nr,h⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨u,hu,yes⟩ := List.any_eq_true.mp h
  have no : s.side i.root = false := by simpa [nonroot] using nr
  exact boundary_pos.mpr (built.crossing (S := s.side) hu root (by simp [yes,no]))

omit f in
theorem paid_twice (built : Builds i.G P.vertices P.edges) (root : i.root ∈ P.vertices)
    (nn : Nonneg T) :
    mass T (meets i P.vertices) + mass T (many i P) ≤ fullLoad T P.edges := by
  unfold fullLoad
  induction T with
  | nil => rw [load_nil];change (0:Rat)+0 ≤ 0;decide +kernel
  | cons p T ih =>
    obtain ⟨s,z⟩ := p
    obtain ⟨hz,more⟩ := List.forall_mem_cons.mp nn
    change 0 ≤ z at hz
    have tail := ih more
    rw [mass_cons,mass_cons,load_cons,if_pos rfl]
    by_cases meet : meets i P.vertices s = true
    · have pos := crossing built root meet
      by_cases twice : 2 ≤ boundary s P.edges
      · have le : (2:Rat) ≤ (boundary s P.edges : Rat) :=
          Rat.natCast_le_natCast.mpr twice
        have := Rat.mul_le_mul_of_nonneg_right le hz
        rw [if_pos meet,if_pos (show many i P s = true by simp [many,meet,twice])]
        grind
      · have eq : boundary s P.edges = 1 := by omega
        rw [if_pos meet,if_neg (show ¬many i P s = true by simp [many,twice]),eq]
        grind
    · have := Rat.mul_nonneg (Rat.natCast_nonneg (a := boundary s P.edges)) hz
      rw [if_neg meet,if_neg (show ¬many i P s = true by simp [many,meet])]
      grind

theorem meet_budget (d : Dual i T) (built : Builds i.G P.vertices P.edges)
    (root : i.root ∈ P.vertices) :
    mass T (meets i P.vertices) + mass T (many i P) ≤ P.cost := by
  have cap := load_cap d (fun _ => true) built.in_graph
  have nn := load_nonneg d.positive (fun _ => false) P.edges
  refine Rat.le_trans (paid_twice built root d.positive) ?_
  change load T (fun _ => true) P.edges + load T (fun _ => false) P.edges ≤ P.cost at cap
  unfold fullLoad
  grind

theorem missed_budget (d : Dual i T) (fixed : i.fixed ⊆ xs) :
    mass T (nonroot i) ≤ mass T (meets i xs) + debt i xs := by
  have split : mass T (nonroot i) ≤ mass T (meets i xs) +
      mass T (assigned i (missingNodes i xs)) := by
    apply mass_subadd d.positive
    intro y hy nr
    by_cases mem : y.1.owner ∈ xs
    · exact Or.inl (Bool.and_eq_true_iff.mpr ⟨nr,List.any_eq_true.mpr ⟨_,mem,y.1.own⟩⟩)
    · exact Or.inr (Bool.and_eq_true_iff.mpr
        ⟨nr,decide_eq_true (missing_iff.mpr ⟨d.index _ hy,mem⟩)⟩)
  have le : mass T (assigned i (missingNodes i xs)) ≤ debt i xs := by
    apply allowance_bound d
    intro v hv
    obtain ⟨mem,out⟩ := missing_iff.mp hv
    exact ⟨mem,fun h => out (fixed h)⟩
  grind

theorem first_half (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (built : Builds i.G P.vertices P.edges) (fixed : i.fixed ⊆ P.vertices) :
    (pruned i).cost/2 + debt i (pruned i).vertices + surplus i P ≤ P.cost + debt i P.vertices := by
  have d := (run_spec i).1.dual
  have := meet_budget d built (fixed List.mem_cons_self)
  have := missed_budget d fixed
  have := pruned_charge conn valid
  have := omitted conn valid
  unfold surplus
  grind

end KMST.Boost.Predicted
