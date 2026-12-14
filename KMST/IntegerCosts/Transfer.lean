import KMST.IntegerCosts.Grid

namespace KMST.IntegerCosts
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [knobs : Tuning]

variable {G : Graph} {k s : Nat} {q : Rat} {t : Tree}

theorem edges (f : Feasible G k t) : t.edges.length = k-1 := by
  rw [← f.quota,f.tree.count,Nat.add_sub_cancel]

theorem zero (h : peak t = 0) : t.cost = 0 := by
  have le : t.cost ≤ (t.edges.length:Rat)*peak t := sum_le _ _ (peak_spec t).2
  rw [h,Rat.mul_zero] at le
  exact Rat.le_antisymm le t.nonneg

private theorem peak_edge (pos : 0 < peak t) : ∃ e ∈ t.edges, peak t = e.weight := by
  have aux (es : List Edge) (x : Rat) :
      let a := es.foldl (fun r e => max r e.weight) x
      a = x ∨ ∃ e ∈ es, a = e.weight := by
    induction es generalizing x with
    | nil => exact Or.inl rfl
    | cons e es ih =>
      rw [List.foldl_cons]
      rcases ih (max x e.weight) with eq|⟨b,hb,eq⟩
      · rw [Rat.max_def] at eq ⊢
        split at eq <;> rename_i hm <;> simp only [hm,if_true,if_false]
        · exact Or.inr ⟨e,List.mem_cons_self,eq⟩
        · exact Or.inl eq
      · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,eq⟩
  exact (aux t.edges 0).resolve_left (show peak t ≠ 0 by grind)

theorem positive_size (a : Feasible G k t) (p : 0 < peak t) : 0 < k-1 := by
  obtain ⟨e,mem,_⟩ := peak_edge p
  rw [← edges a]
  exact List.length_pos_of_mem mem

theorem total_nat {es : List Edge} (h : es ⊆ (rounded G s q).oriented) :
    ∃ b ≤ es.length * limit s, total Edge.weight es = (b:Rat) := by
  induction es with
  | nil => exact ⟨0,Nat.zero_le _,rfl⟩
  | cons e es ih =>
    obtain ⟨mem,sub⟩ := List.cons_subset.mp h
    obtain ⟨b,le,eq⟩ := integral _ _ _ _ mem
    obtain ⟨c,cap,hc⟩ := ih sub
    exact ⟨b+c,by rw [List.length_cons,Nat.succ_mul];omega,
      by rw [total,hc,eq,Rat.natCast_add]⟩

theorem cost_nat (f : Feasible (rounded G s q) k t) : ∃ b : Nat, t.cost = (b:Rat) := by
  obtain ⟨b,_,eq⟩ := total_nat f.tree.in_graph
  exact ⟨b,eq⟩

/-- Integer-valued distances even when paths use more than k vertices. -/
theorem distance_nat (conn : Connected G) (s : Nat) (q : Rat) {u v : Nat}
    (hu : u < G.n) (hv : v < G.n) :
    ∃ b ≤ (G.n-1)*limit s, Metric.distance (rounded G s q) u v = (b:Rat) := by
  obtain ⟨walk,len,_⟩ := Metric.shortest (connected s q conn) hu hv
  obtain ⟨b,le,eq⟩ := total_nat walk.input
  exact ⟨b,Nat.le_trans le (Nat.mul_le_mul_right _ len),eq⟩

/-- A common bit bound for the input labels of the core and its cost guesses. -/
theorem word_bound {b : Nat} (h : b ≤ limit s) :
    b.log2 + 1 ≤ exponent + 2 + 2*(s.log2 + 1) := by
  have a : s ≤ 2^(s.log2 + 1) := Nat.le_of_lt Nat.lt_log2_self
  have bound : b ≤ 2^((exponent+1) + 2*(s.log2+1)) := by
    rw [Nat.pow_add,Nat.two_mul,Nat.pow_add 2 (s.log2+1) (s.log2+1)]
    have le := Nat.mul_le_mul_left (2^(exponent+1)) (Nat.mul_le_mul a a)
    apply Nat.le_trans h
    unfold limit upper lower M
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_assoc (2*2^exponent), Nat.mul_comm 2 (2^exponent)]
    rw [Nat.pow_succ] at le
    exact le
  by_cases hz : b = 0
  · simp [hz];omega
  have le := (Nat.le_log2 (n := 2^((exponent+1) + 2*(s.log2+1)))
    (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr (Nat.le_trans (Nat.log2_self_le hz) bound)
  rw [Nat.log2_two_pow] at le
  omega

structure Scale (G : Graph) (k s : Nat) (q : Rat) : Prop where
  size : k-1 = s
  positive : 0 < s
  price : 0 < q
  anchorTree : Feasible G k (anchor G k)
  peakEq : peak (anchor G k) = q
  any : ∀ u, Feasible G k u → q ≤ peak u

theorem Scale.lower_bound (a : Scale G k s q) (f : Feasible (rounded G s q) k t) :
    (lower s : Rat) ≤ t.cost := by
  obtain ⟨h,eq,_⟩ := unit_spec a.positive a.price
  obtain ⟨good,back⟩ := restored f
  have price := a.price
  have ge := a.any _ good
  obtain ⟨e,mem,attains⟩ := peak_edge (t := restore G s q t) (by grind)
  have hit : convert s q e ∈ t.edges := by
    rw [← back]
    exact List.mem_map.mpr ⟨e,mem,rfl⟩
  apply Rat.le_trans _ (edge_le_total hit)
  have le : lower s ≤ upper s := Nat.le_mul_of_pos_right _ a.positive
  by_cases b : label s q e < limit s
  · have small : (convert s q e).weight < (limit s:Rat) := Rat.natCast_lt_natCast.mpr b
    have hi := (rounded_down h e).2 small
    have lt : (lower s : Rat) < (convert s q e).weight+1 := by
      apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt h)
      rw [eq]
      grind
    have n : lower s < label s q e + 1 := Rat.natCast_lt_natCast.mp
      (by rw [Rat.natCast_add];exact lt)
    exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt_succ n)
  · exact Rat.natCast_le_natCast.mpr (show lower s ≤ label s q e by unfold limit at b;omega)

theorem Scale.upper_bound (a : Scale G k s q) (f : Optimal (rounded G s q) k t) :
    t.cost ≤ (upper s : Rat) := by
  obtain ⟨h,eq,_⟩ := unit_spec a.positive a.price
  have ok := a.anchorTree
  have le := sum_le _ _ (peak_spec (anchor G k)).2
  rw [edges ok,a.size,a.peakEq] at le
  apply Rat.le_trans (f.2 _ (feasible_project s q ok))
  apply Rat.le_of_mul_le_mul_right _ h
  apply Rat.le_trans (projection h (anchor G k)).1
  rw [upper,Rat.natCast_mul,Rat.mul_comm (lower s : Rat),Rat.mul_assoc,eq]
  exact le

theorem Scale.hit (a : Scale G k s q) (f : Optimal (rounded G s q) k t) :
    ∃ B ∈ guesses s, Guess explicit B t.cost := by
  obtain ⟨b,r⟩ := cost_nat f.1
  have lo := a.lower_bound f.1
  have hi := a.upper_bound f
  rw [r] at lo hi ⊢
  exact covers a.positive (Rat.natCast_le_natCast.mp lo) (Rat.natCast_le_natCast.mp hi)

/-- An R-approximation below two loses at most 1/M, charged only once. -/
theorem Scale.transfer (a : Scale G k s q) {R : Rat} (nn : 0 ≤ R) (lt : R < 2)
    {O : Tree} (opt : Optimal (rounded G s q) k O) (f : Feasible (rounded G s q) k t)
    (paid : t.cost ≤ R*O.cost) (u : Tree) (fu : Feasible G k u) :
    (restore G s q t).cost ≤ (R + 1/(M:Rat))*u.cost := by
  obtain ⟨h,_,unitEq⟩ := unit_spec a.positive a.price
  obtain ⟨good,back⟩ := restored f
  have small : t.cost < (limit s : Rat) := by
    have hi := Rat.mul_le_mul_of_nonneg_left (a.upper_bound opt) nn
    have strict := Rat.mul_lt_mul_of_pos_right lt
      (Rat.natCast_pos.mpr (show 0 < upper s from Nat.mul_pos
        (Nat.mul_pos M_pos a.positive) a.positive))
    rw [limit,Rat.natCast_mul]
    grind
  have le := (projection h (restore G s q t)).2
  rw [back,edges good,a.size,unitEq] at le
  have low := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (opt.2 _ (feasible_project s q fu)) (Rat.le_of_lt h)) (projection h u).1
  have fee := Rat.mul_le_mul_of_nonneg_left low nn
  have cost := Rat.mul_le_mul_of_nonneg_right paid (Rat.le_of_lt h)
  have extra := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (a.any u fu) (peak_cost u))
    (show (0:Rat) ≤ 1/(M:Rat) by
      have mp := Rat.natCast_pos.mpr M_pos
      apply Rat.le_of_mul_le_mul_right _ mp
      rw [Rat.zero_mul,Rat.div_mul_cancel (by grind)]
      decide)
  have inc : q/(M:Rat) = 1/(M:Rat)*q := by rw [Rat.div_def,Rat.div_def,Rat.one_mul,Rat.mul_comm]
  have charge := le small
  rw [inc] at charge
  rw [Rat.mul_assoc] at cost
  rw [Rat.add_mul]
  have combine {x y z w : Rat} (a : x ≤ y) (b : z ≤ w) : x+z ≤ y+w := by grind
  exact Rat.le_trans charge (combine (Rat.le_trans cost fee) extra)

end KMST.IntegerCosts
