import KMST.Boost.Join
import KMST.Boost.Benchmark

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {X : List Nat} {a b c : Nat → Nat} {u v w : Nat}
    {S R : State} {i : Input}

abbrev Steiner := Input → List Nat → Tree

/-- The Steiner subroutine must accept arbitrarily many terminals. -/
def ApproxSteiner (solve : Steiner) :=
  ∀ (i : Input) (X : List Nat), Connected i.G → Purchase.Complete i.G → X ⊆ i.vertices →
    i.root ∈ X → X.Nodup →
    let t := solve i X
    Builds i.G t.vertices t.edges ∧ X ⊆ t.vertices ∧
      ∀ J : Tree, Builds i.G J.vertices J.edges → X ⊆ J.vertices → t.cost ≤ σ * J.cost

variable [f : Funding] {P : Tree} {solve : Steiner}

def first (i : Input) := KMST.Test.connect i.root (pruned i).edges

def second (solve : Steiner) (i : Input) := solve i (liveSet i)

theorem first_tree (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) :
    Rooted i (first i) ∧ (pruned i).vertices ⊆ (first i).vertices ∧
      (first i).cost ≤ (pruned i).cost := by
  have ok := (prune_spec conn valid).1
  have span : Metric.Spans [i.root] (pruned i).edges (pruned i).vertices := by
    intro q root closed v hv
    exact (ok.tree.joined q closed v hv _ (ok.keep List.mem_cons_self)).trans
      (root _ List.mem_cons_self)
  obtain ⟨tree,inc,cost⟩ := connector i _ ok.tree.input span
  exact ⟨⟨tree,inc (ok.keep List.mem_cons_self)⟩,inc,cost⟩

theorem second_tree (spec : ApproxSteiner solve) (conn : Connected i.G)
    (full : Purchase.Complete i.G) :
    let t := second solve i
    Rooted i t ∧ liveSet i ⊆ t.vertices ∧
      ∀ J : Tree, Builds i.G J.vertices J.edges → liveSet i ⊆ J.vertices → t.cost ≤ σ * J.cost := by
  obtain ⟨tree,inc,le⟩ := spec i (liveSet i) conn full
    (fun _ hv => (alive_iff.mp hv).1) (root_alive i) (List.nodup_range.sublist List.filter_sublist)
  exact ⟨⟨tree,inc (root_alive i)⟩,inc,le⟩

theorem combined (spec : ApproxSteiner solve) (conn : Connected i.G) (full : Purchase.Complete i.G)
    (valid : i.fixed ⊆ i.vertices) (built : Builds i.G P.vertices P.edges)
    (fixed : i.fixed ⊆ P.vertices) :
    let t := first i
    let u := second solve i
    t.cost/2 + debt i t.vertices + 3/4*u.cost + debt i u.vertices ≤
      (1+3/2*(σ/2))*(P.cost+2*debt i P.vertices) := by
  obtain ⟨_,sub,cost⟩ := first_tree conn valid
  obtain ⟨_,cover,cmp⟩ := second_tree spec conn full
  obtain ⟨D,J,nn,tree,inc,cheap,paid⟩ := comparison conn built fixed
  have lower := debt_anti i sub
  have upper := first_half conn valid built fixed
  have le := cmp J tree inc
  have pay := paid _ cover
  unfold σ at *
  grind

end KMST.Boost.Predicted
