import KMST.Boost.LimbCost

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {X : List Nat} {a b c : Nat → Nat} {u v w : Nat}
    {S R : State} {i : Input}

variable [f : Funding] {p : Nat} {P : Tree} {ev : Alarm} {t : Tree}

def paths (i : Input) (a : Nat → Nat) (X : List Nat) :=
  X.flatMap (fun p => (limb i a p).edges)

omit f in
theorem ticket_split {T : Trace} {xs : List Nat} (fresh : p ∉ xs) (a : Nat → Nat) (P : Tree) :
    mass T (ticket P a p) +
        mass T (fun s => !P.vertices.any s.side && decide (a s.owner ∈ xs)) =
      mass T (fun s => !P.vertices.any s.side && decide (a s.owner ∈ p::xs)) := by
  induction T with
  | nil => exact Rat.add_zero _
  | cons z T ih =>
    obtain ⟨s,d⟩ := z
    simp only [mass_cons,ticket]
    by_cases eq : a s.owner = p
    · simp only [eq,BEq.rfl,List.mem_cons,fresh,or_false,decide_true,decide_false,
        Bool.and_false,Bool.and_true,Bool.false_eq_true,if_false]
      grind
    · simp only [List.mem_cons,eq,false_or,show (a s.owner == p) = false by simp [eq],
        Bool.and_false,Bool.false_eq_true,if_false]
      grind

omit f in
theorem tickets (T : Trace) {xs : List Nat} (nd : xs.Nodup) (a : Nat → Nat) (P : Tree) :
    total (fun p => mass T (ticket P a p)) xs =
      mass T (fun s => !P.vertices.any s.side && decide (a s.owner ∈ xs)) := by
  induction xs with
  | nil =>
    clear nd
    induction T with
    | nil => rfl
    | cons z T ih =>
      obtain ⟨s,d⟩ := z
      rw [mass_cons]
      simp only [List.not_mem_nil,decide_false,Bool.and_false,Bool.false_eq_true,if_false,Rat.zero_add]
      simpa [total] using ih
  | cons p xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [total,ih nd,ticket_split fresh]

theorem paths_cost (h : Anchors P.vertices (run i) a) (conn : Connected i.G)
    (built : Builds i.G P.vertices P.edges) (fixed : i.fixed ⊆ P.vertices)
    (hist : ∀ z ∈ (run i).phases, Compatible P.vertices z.label a) :
    total Edge.weight (paths i a P.vertices) ≤ 2 * debt i P.vertices := by
  have bound (xs : List Nat) (sub : xs ⊆ P.vertices) :
      total Edge.weight (paths i a xs) ≤
      2 * total (fun p => mass (run i).trace (ticket P a p)) xs := by
    induction xs with
    | nil => simp [paths,total,Rat.mul_zero]
    | cons p xs ih =>
      obtain ⟨mem,tail⟩ := List.cons_subset.mp sub
      have fee := limb_cost conn (h.trim conn mem (built.valid _ mem)) hist
      change total Edge.weight ((limb i a p).edges ++ paths i a xs) ≤ _
      rw [total_append,total]
      unfold Tree.cost at fee
      have := ih tail
      grind
  have le := bound _ (List.Subset.refl _)
  rw [tickets _ built.distinct] at le
  have d := (run_spec i).1.dual
  refine Rat.le_trans le (Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (mass_mono d.positive ?_) (missed d fixed)) (by decide))
  intro x _ hit
  have away := (Bool.and_eq_true_iff.mp hit).1
  refine Bool.and_eq_true_iff.mpr ⟨?_,away⟩
  have no : x.1.side i.root ≠ true := fun yes => by
    have inc : P.vertices.any x.1.side = true := List.any_eq_true.mpr
      ⟨_,fixed List.mem_cons_self,yes⟩
    simp [inc] at away
  simp [nonroot,no]

theorem paths_inside (h : Anchors P.vertices (run i) a) (conn : Connected i.G)
    (built : Builds i.G P.vertices P.edges) : paths i a P.vertices ⊆ i.G.oriented := by
  intro e he
  obtain ⟨p,mem,he⟩ := List.mem_flatMap.mp he
  exact (h.trim conn mem (built.valid _ mem)).tree.input he

end KMST.Boost.Predicted
