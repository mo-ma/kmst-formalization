import KMST.Bit.Probability

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.Bit
open KMST.Test

structure MetricFit (G : Graph) (h : PrizeFlow.Labels) (d n : Nat) : Prop where
  pos : 0 < d
  cap : d ≤ 2^n
  cost : ∀ e ∈ G.oriented, On d n e.weight
  credit : ∀ u, On d n (reward * h u)

variable {G : Graph} {q : Scale} {h : PrizeFlow.Labels} {d n N m b : Nat}
  {a : Block} {t : Tree} {x y : Nat} {bs : Chain}

theorem MetricFit.widen (fit : MetricFit G h d n) (pos : 0 < b) (le : b ≤ 2^m) :
    MetricFit G h (d*b) (n+m) := by
  refine ⟨Nat.mul_pos fit.pos pos,?_,fun _ he => (fit.cost _ he).widen le,
    fun _ => (fit.credit _).widen le⟩
  rw [Nat.pow_add];exact Nat.mul_le_mul fit.cap le

theorem MetricFit.mono (fit : MetricFit G h d n) (le : n ≤ m) :
    MetricFit G h d m :=
  ⟨fit.pos,Nat.le_trans fit.cap (Nat.pow_le_pow_right (by decide) le),
    fun _ he => (fit.cost _ he).mono le,fun _ => (fit.credit _).mono le⟩

theorem MetricFit.distance (fit : MetricFit G h d n) (conn : Connected G)
    (hx : x < G.n) (hy : y < G.n) : On d (n+G.n) (Metric.distance G x y) := by
  obtain ⟨walk,len,_⟩ := Metric.shortest conn hx hy
  exact On.sum (fun _ he => fit.cost _ (walk.input he)) (Nat.le_trans len
    (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt Nat.lt_two_pow_self)))

theorem MetricFit.tree (fit : MetricFit G h d n) (tree : Builds G t.vertices t.edges) :
    On d (n+G.n) t.cost := by
  have len := length_subset tree.distinct (ys := List.range G.n)
    (fun _ hv => List.mem_range.mpr (tree.valid _ hv))
  rw [List.length_range,tree.count] at len
  exact On.sum (fun _ he => fit.cost _ (tree.in_graph he))
    (Nat.le_trans (Nat.le_of_lt len) (Nat.le_of_lt Nat.lt_two_pow_self))

theorem MetricFit.block (fit : MetricFit G q.h d n) (conn : Connected G)
    (ha : a ∈ blocks q G) : On d (n+G.n+1) (a.price q G) := by
  obtain ⟨_,_,lab,_⟩ := blocks_spec ha
  have len := length_subset lab.nd lab.sub
  rw [List.length_range] at len
  rw [Block.price,← Growth.total_mul]
  exact (fit.tree (t := a.tree G) (block_tree conn ha).feasible.1).minus
    (On.sum (fun _ _ => fit.credit _) (Nat.le_trans len (Nat.le_of_lt Nat.lt_two_pow_self)))

theorem MetricFit.fare (fit : MetricFit G q.h d n) (conn : Connected G)
    (rel : Relaxed q G bs) (hx : x < G.n) (hy : y < G.n) :
    On d (n+G.n+2+bs.length) (KMST.Test.fare q G y bs x) := by
  induction bs generalizing x with
  | nil => exact (fit.distance conn hx hy).mono (by simp only [List.length_nil];omega)
  | cons a bs ih =>
    have ha := rel.valid List.mem_cons_self
    obtain ⟨left,right,_⟩ := blocks_spec ha
    have part := ((fit.distance conn hx left).mono (Nat.le_succ _)).plus (fit.block conn ha)
    rw [KMST.Test.fare,List.length_cons,← Nat.add_assoc]
    exact (part.mono (Nat.le_add_right _ _)).plus (ih rel.tail right)

theorem MetricFit.link (fit : MetricFit G q.h d n) (conn : Connected G) (cost : On d n (fee q))
    (hx : x < G.n) (hy : y < G.n) : On d (n+G.n+2+G.n+1) (KMST.Test.link q G x y).weight := by
  obtain ⟨rel,len,_⟩ := best_spec q G x y
  have value := fit.fare conn rel hx hy
  simp only [KMST.Test.link]
  split
  · exact (cost.mono (by omega)).plus (value.mono (Nat.add_le_add_left len _))
  · exact .zero _ _

def metricIncrease (m N : Nat) := m + N + 2 + N + 1

theorem MetricFit.change (fit : MetricFit G q.h d n) (conn : Connected G)
    (cost : Small m (fee q)) : ∃ f,
    MetricFit (KMST.Test.change q G) q.h f (n + metricIncrease m G.n) := by
  have old := fit.widen (fee q).den_pos cost.2
  have value : On (d*(fee q).den) (n+m) (fee q) := by
    rw [Nat.mul_comm d,Nat.add_comm];exact (On.self cost).widen fit.cap
  rw [show n+metricIncrease m G.n = n+m+G.n+2+G.n+1 by unfold metricIncrease;omega]
  have prev := old.mono (show n+m ≤ n+m+G.n+2+G.n+1 by omega)
  refine ⟨_,prev.pos,prev.cap,?_,prev.credit⟩
  intro e he
  have hx : e.u < G.n := (Graph.oriented_bounds he).1
  have hy : e.v < G.n := (Graph.oriented_bounds he).2
  rcases edge_cases he with mem|eq|eq
  · exact prev.cost e mem
  · rw [eq];exact old.link conn value hx hy
  · rw [eq];exact old.link conn value hy hx

end KMST.Bit
