import KMST.Test.Simulate

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

/-! Compare two executions of the same scale, including an empty
scale in either execution. Only labels used by the witness must agree. -/
structure Parallel (q : Scale) (G : Graph) (p : Scale) (H : Graph) : Prop where
  size : H.n = G.n
  root : p.root = q.root
  cap : p.cap = q.cap
  upper : p.upper = q.upper
  same : ∀ u, q.listed G u → p.h u = q.h u → p.active u = true

def Fixed (p q : Scale) (us : List Nat) := ∀ u ∈ us, p.h u = q.h u

variable {p q : Scale} {G H : Graph} {us vs : List Nat} {a : Block} {bs : Chain}
  {x y : Nat} {e : Edge}

theorem Fixed.pull (h : Fixed p q us) (sub : vs ⊆ us) : Fixed p q vs :=
  fun _ hv => h _ (sub hv)

theorem Parallel.threshold (par : Parallel q G p H) : Test.threshold p = Test.threshold q := by
  rw [Test.threshold,Test.threshold,par.upper]

theorem Parallel.block (par : Parallel q G p H) (ha : a ∈ blocks q G)
    (same : Fixed p q a.ids) : a ∈ blocks p H := by
  obtain ⟨mem,ok⟩ := List.mem_filter.mp ha
  have eq : total p.h a.ids = total q.h a.ids := total_congr same
  have other : Block.qualified p a := by
    obtain ⟨_,_,lab,lo,hi⟩ := blocks_spec ha
    rw [Block.qualified,par.threshold,eq]
    exact ⟨lab.nd,fun _ h => par.same _ (lab.mem _ h) (same _ h),lo,hi⟩
  apply List.mem_filter.mpr
  exact ⟨by rw [par.size,par.cap];exact mem,decide_eq_true other⟩

theorem Parallel.route (par : Parallel q G p H) (sub : bs ⊆ blocks q G)
    (same : Fixed p q (ids bs)) : bs ⊆ blocks p H :=
  fun _ h => par.block (sub h) (same.pull (fun _ hu => List.mem_flatMap.mpr ⟨_,h,hu⟩))

private theorem add_price {a b c x y z w : Rat} (i : a ≤ x) (j : b ≤ y) (k : c ≤ z) :
    a+(b-w)+c ≤ x+(y-w)+z := by grind

theorem Parallel.fare (par : Parallel q G p H) (cur : Connected G) (old : Connected H)
    (sub : bs ⊆ blocks q G) (same : Fixed p q (ids bs))
    (hx : x < G.n) (hy : y < G.n) (stable : Stable H (pool (journey G y bs x))) :
    Test.fare p H y bs x ≤ Test.fare q G y bs x := by
  induction bs generalizing x with
  | nil =>
    simp only [journey,pool,List.flatMap_cons,List.flatMap_nil,List.append_nil] at stable
    exact Stable.travel stable old cur par.size hx hy
  | cons a bs ih =>
    obtain ⟨ha,tail⟩ := List.cons_subset.mp sub
    obtain ⟨src,dst,_⟩ := blocks_spec ha
    have st : Stable H (Metric.path G x a.src ++ ((a.tree G).edges ++ pool (journey G y bs a.dst))) :=
      stable
    have start := Stable.travel (st.pull (fun _ h => List.mem_append_left _ h))
      old cur par.size hx src
    have mid : Stable H (a.tree G).edges := st.pull
      (fun _ h => List.mem_append_right _ (List.mem_append_left _ h))
    have edge : (a.tree H).cost ≤ (a.tree G).cost :=
      mid.tree old par.size (block_tree cur ha).feasible List.mem_cons_self
    have rest := ih tail (same.pull (fun _ h => List.mem_append_right _ h)) dst
      (st.pull (fun _ h => List.mem_append_right _ (List.mem_append_right _ h)))
    have eq : total p.h a.ids = total q.h a.ids :=
      total_congr (same.pull (fun _ h => List.mem_append_left _ h))
    rw [Test.fare,Test.fare,Block.price,Block.price,eq]
    exact add_price start edge rest

theorem Parallel.quote (par : Parallel q G p H) (cur : Failed q G) (old : Failed p H)
    (hx : x < G.n) (hy : y < G.n)
    (same : Fixed p q (items (optimized q G x y)))
    (stable : Stable H (pool (optimized q G x y))) :
    (link p H x y).weight ≤ (link q G x y).weight := by
  rw [optimized,journey_ids] at same
  have sub := (best_spec q G x y).1.valid
  have le := old.offer (par.route sub same) (cur.unique hx hy) x y
  have debt := par.fare cur.conn old.conn sub same hx hy stable
  rw [cur.link_eq,Test.quote]
  rw [fee,par.threshold] at le
  exact Rat.le_trans le ((show ∀ a b c : Rat, b ≤ c → a+b ≤ a+c by intros;grind)
    _ _ _ debt)

theorem direct_distance (conn : Connected G) (he : e ∈ G.oriented) :
    Metric.distance G e.u e.v ≤ e.weight := by
  obtain ⟨hu,hv⟩ := Graph.oriented_bounds he
  have le := (Metric.shortest conn hu hv).2.2 _ (Walk.one he)
  rw [total,total,Rat.add_zero] at le
  exact le

theorem decrease (conn : Connected G) (q : Scale) (hx : x < G.n) (hy : y < G.n) :
    Metric.distance (change q G) x y ≤ Metric.distance G x y := by
  have sub : (Metric.path G x y) ⊆ (change q G).oriented :=
    List.Subset.trans (Metric.shortest conn hx hy).1.input (kept q G)
  have w := (Metric.shortest conn hx hy).1
  refine route_price (change_conn q conn) hx sub ?_
  intro S ne
  apply Classical.byContradiction
  intro bad
  exact ne (w.agree _ (fun a ha => Classical.byContradiction (fun no => bad ⟨a,ha,no⟩)))

theorem Parallel.decreased (par : Parallel q G p H) (cur : Failed q G) (old : Failed p H)
    (he : e ∈ (change q G).oriented) (fell : fallen (change p H) e = true)
    (same : Fixed p q (items (recipe q G e))) :
    ¬ Stable H (pool (recipe q G e)) := by
  intro stable
  obtain ⟨hu,hv⟩ := Graph.oriented_bounds he
  have u : e.u < H.n := by rw [par.size];exact hu
  have v : e.v < H.n := by rw [par.size];exact hv
  have price : Metric.distance (change p H) e.u e.v ≤ e.weight := by
    rw [recipe] at same stable
    split at same
    · rename_i mem
      rw [if_pos mem] at stable
      have no : ¬ fallen H e = true := stable e List.mem_cons_self
      apply Rat.le_trans (decrease old.conn p u v)
      exact unless_lt (fun h => no (decide_eq_true h))
    · rename_i orig
      rw [if_neg orig] at stable
      split at same
      · rename_i yes
        rw [if_pos yes] at stable
        have cost := par.quote cur old hu hv same stable
        rw [← congrArg Edge.weight yes] at cost
        exact Rat.le_trans (direct_distance (e := link p H e.u e.v) (change_conn p old.conn) (link_mem p u v)) cost
      · rename_i no
        rw [if_neg no] at stable
        have yes := ((edge_cases he).resolve_left orig).resolve_left no
        have cost := par.quote cur old hv hu (same.pull (backward_ids _).symm.subset)
          (stable.pull (backward_edges _).symm.subset)
        have eq : e.weight = (link q G e.v e.u).weight := by
          have val := congrArg Edge.weight yes;exact val
        rw [← eq] at cost
        exact Rat.le_trans (direct_distance (e := (link p H e.v e.u).flip) (change_conn p old.conn)
          (Graph.flip_mem (link_mem p v u))) cost
  have lt : e.weight < Metric.distance (change p H) e.u e.v := of_decide_eq_true fell
  grind

end KMST.Test
