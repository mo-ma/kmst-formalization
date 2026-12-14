import KMST.Test.Discard

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Root pairs certify an immediate improvement or bound every label by
a known metric distance. In particular a failed scan forces all labels
of any zero-cost comparison tree to vanish. -/
namespace KMST.Test
open Growth PrizeFlow

def rootHit (i : Input) (h : Labels) (v : Nat) :=
  decide (0 < h v ∧ Metric.distance i.G i.root v ≤ explicit.alpha * h v)

def rootScan (i : Input) (h : Labels) := i.vertices.find? (rootHit i h)

def rootConnection (i : Input) (v : Nat) : Connection :=
  ⟨⟨i.root,[v]⟩,connect i.root (Metric.path i.G i.root v)⟩

variable {i : Input} {v : Nat} {h old : Labels} {t : Tree}

theorem rootScan_zero (i : Input) : rootScan i (fun _ => 0) = none := by
  exact List.find?_eq_none.mpr (fun _ _ => by simp [rootHit])

theorem rootScan_positive (conn : Connected i.G) (hz : h i.root = 0)
    (prior : rootScan i old = none) (yes : rootScan i h = some v) :
    Positive i old h (rootConnection i v) := by
  have hv := List.mem_of_find?_eq_some yes
  have hit := List.find?_some yes
  obtain ⟨pos,price⟩ := of_decide_eq_true hit
  have ne : i.root ≠ v := by intro eq;rw [← eq,hz] at pos;contradiction
  have fresh : old v ≠ h v := by
    intro eq
    have no := List.find?_eq_none.mp prior v hv
    unfold rootHit at no
    rw [eq] at no
    exact no hit
  have valid : [i.root,v] ⊆ i.vertices := List.cons_subset.mpr
    ⟨List.mem_range.mpr i.validRoot,fun _ h => (List.mem_singleton.mp h).symm ▸ hv⟩
  have walk := (Metric.shortest conn i.validRoot (List.mem_range.mp hv)).1
  have span : Metric.Spans [i.root] (Metric.path i.G i.root v) [i.root,v] := by
    intro S start closed w hw
    have same := walk.agree S closed
    have := start _ List.mem_cons_self
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    grind
  obtain ⟨tree,cover,cost⟩ := connect_spec i.validRoot walk.input span
  refine ⟨valid,by simp [rootConnection,PrizeFlow.Set.nodes,ne],by simp [rootConnection],?_,
    .inl rfl,tree,cover,?_,⟨v,by simp [rootConnection,PrizeFlow.Set.nodes],pos,fresh⟩⟩
  · intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact pos
  · change _ ≤ explicit.alpha * (h v + 0)
    rw [Rat.add_zero]
    exact Rat.le_trans cost price

theorem rootScan_lt (no : rootScan i h = none) (hv : v ∈ i.vertices) (pos : 0 < h v) :
    h v < Metric.distance i.G i.root v := by
  have neg := List.find?_eq_none.mp no v hv
  have le := Rat.mul_le_mul_of_nonneg_right
    (Rat.le_of_lt parameters_valid.alphaLo) (Rat.le_of_lt pos)
  rw [Rat.one_mul] at le
  simp only [rootHit,decide_eq_true_eq] at neg
  grind

theorem rootScan_upper (conn : Connected i.G) (complete : Purchase.Complete i.G)
    (no : rootScan i h = none) (hv : v ∈ i.vertices) :
    h v < magnitude (precision i.G) := by
  by_cases pos : 0 < h v
  · obtain ⟨e,he,u,w⟩ := complete _ i.validRoot _ (List.mem_range.mp hv)
    have input : e ∈ i.G.oriented := List.mem_append_left _ he
    have le := Rat.le_trans (direct_distance conn input)
      (Rat.le_trans (edge_bounds input 0).1 (magnitude_ge _))
    rw [u,w] at le
    exact (show ∀ x y z : Rat, x < y → y ≤ z → x < z by intros;grind)
      _ _ _ (rootScan_lt no hv pos) le
  have := magnitude_pos (precision i.G)
  grind

theorem rootScan_cost (conn : Connected i.G)
    (no : rootScan i h = none) (lab : Labeling i h)
    (tree : Builds i.G t.vertices t.edges) (root : i.root ∈ t.vertices)
    (free : ¬ 0 < t.cost) : total h t.vertices = 0 := by
  apply total_zero
  intro v hv
  have inside : v ∈ i.vertices := List.mem_range.mpr (tree.valid _ hv)
  have nn := lab.2 _ inside
  have le : Metric.distance i.G i.root v ≤ t.cost := diameter conn tree root hv
  have lt := rootScan_lt no inside
  grind

end KMST.Test
