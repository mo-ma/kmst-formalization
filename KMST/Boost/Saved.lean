import KMST.Boost.Survivors

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable [f : Funding] {i : Input} {T : Trace} {P Q : Tree} {s : Site} {es : List Edge}
    {xs ys : List Nat} {w : Nat}

def reserved (i : Input) (xs : List Nat) : Growth.Test := fun x =>
  emptyOfLive i x && xs.any x.side

omit f in
theorem lost_edge {keep drop : List Edge} (built : Builds i.G P.vertices P.edges)
    (root : i.root ∈ P.vertices) (parts : P.edges.Perm (keep ++ drop))
    (minimal : Minimal i.root (fun w => w ∈ xs) keep) (hit : meets i P.vertices s = true)
    (few : many i P s ≠ true) (away : xs.any s.side ≠ true) : 0 < boundary s drop := by
  have pos := crossing built root hit
  have nr : s.side i.root = false := by
    simpa [nonroot] using (Bool.and_eq_true_iff.mp hit).1
  have eq : boundary s P.edges = boundary s keep + boundary s drop :=
    (parts.countP_eq _).trans List.countP_append
  have one : ¬2 ≤ boundary s P.edges :=
    fun hn => few (Bool.and_eq_true_iff.mpr ⟨hit,decide_eq_true hn⟩)
  have off : ∀ v, v ∈ xs → s.side v = s.side i.root := by
    intro v hv
    rw [nr]
    exact Bool.eq_false_iff.mpr (fun yes => away (List.any_eq_true.mpr ⟨_,hv,yes⟩))
  have := minimal.twice off
  omega

theorem charges {keep drop : List Edge} (built : Builds i.G P.vertices P.edges)
    (root : i.root ∈ P.vertices) (parts : P.edges.Perm (keep ++ drop))
    (minimal : Minimal i.root (fun w => w ∈ xs) keep) (nn : Nonneg T) :
    mass T (emptyOfLive i) + mass T (newLive i P) ≤
      mass T (misses i P) + mass T (many i P) + fullLoad T drop + mass T (reserved i xs) := by
  unfold fullLoad
  induction T with
  | nil => rw [load_nil];simp [mass,total,Rat.add_zero]
  | cons p T ih =>
    obtain ⟨s,z⟩ := p
    obtain ⟨hz,more⟩ := List.forall_mem_cons.mp nn
    change 0 ≤ z at hz
    have tail := ih more
    have le := Rat.mul_nonneg (Rat.natCast_nonneg (a := boundary s drop)) hz
    simp only [mass_cons,load_cons,if_true]
    by_cases hit : meets i P.vertices s = true
    · have yes := (Bool.and_eq_true_iff.mp hit).2
      have miss : misses i P s = false := by simp [misses,yes]
      have live : newLive i P s = false := by simp [newLive,miss]
      simp only [miss,live,Bool.false_eq_true,if_false]
      by_cases empty : emptyOfLive i s = true
      · by_cases many' : many i P s = true
        · rw [if_pos many'];split <;> split <;> grind
        by_cases away : xs.any s.side = true
        · rw [if_pos (show reserved i xs s = true by simp [reserved,empty,away])]
          split <;> grind
        have ge : (1:Rat) ≤ (boundary s drop : Rat) :=
          Rat.natCast_le_natCast.mpr (lost_edge built root parts minimal hit many' away)
        have := Rat.mul_le_mul_of_nonneg_right ge hz
        rw [if_pos empty,if_neg many'];split <;> grind
      · rw [if_neg empty];split <;> split <;> grind
    · have piece : (if emptyOfLive i s then z else 0) + (if newLive i P s then z else 0) =
          (if misses i P s then z else 0) := by
        cases nr : nonroot i s <;> cases alive : (liveSet i).any s.side <;>
          cases meet : P.vertices.any s.side <;>
            simp [meets,emptyOfLive,newLive,misses,nr,alive,meet,Rat.zero_add,Rat.add_zero] at hit ⊢
      have other : many i P s = false := by simp [many,hit]
      simp only [other,Bool.false_eq_true,if_false]
      grind

theorem debt_bound {keep drop : List Edge} (built : Builds i.G P.vertices P.edges)
    (fixed : i.fixed ⊆ P.vertices) (parts : P.edges.Perm (keep ++ drop))
    (minimal : Minimal i.root (fun w => w ∈ xs) keep)
    (cover : liveSet i ⊆ ys)
    (inject : mass (run i).trace (reserved i xs) ≤ mass (run i).trace (newLive i P)) :
    debt i ys ≤ debt i P.vertices + surplus i P + total Edge.weight drop := by
  have d := (run_spec i).1.dual
  have := charges built (fixed List.mem_cons_self) parts minimal d.positive
  have := unpaid cover
  have := missed d fixed
  have bound : fullLoad (run i).trace drop ≤ total Edge.weight drop := by
    have cap := load_cap d (fun _ => true) (es := drop)
      (fun _ he => built.in_graph (parts.symm.subset (List.mem_append_right _ he)))
    have nn := load_nonneg d.positive (fun _ => false) drop
    change fullLoad (run i).trace drop + load (run i).trace (fun _ => false) drop ≤ _ at cap
    grind
  unfold surplus
  grind

end KMST.Boost.Predicted
