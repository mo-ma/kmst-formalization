import KMST.Steiner.Decompose

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance tuneComparison : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

variable {H z n m k : Nat} {c a b : Cluster} {vs ws : List Nat}

theorem total_const {α : Type} (r : Rat) (xs : List α) :
    total (fun _ => r) xs = xs.length * r := by
  induction xs with
  | nil => simp [total,Rat.zero_mul]
  | cons a xs ih => rw [total,ih,List.length_cons];grind

theorem at_most_mean {f : Nat → Rat} {W : Rat}
    (bound : total f (offsets H) ≤ (↑H+1)*W) : ∃ d ≤ H, f d ≤ W := by
  obtain ⟨d,eq,_⟩ := Test.has_least f (show 0 ∈ offsets H from List.mem_range.mpr (by omega))
  obtain ⟨mem,best⟩ := Test.least_some eq
  refine ⟨d,Nat.le_of_lt_succ (List.mem_range.mp mem),?_⟩
  have h := sum_le (f := fun _ => f d) best
  rw [total_const,offsets,List.length_range] at h
  apply Rat.le_of_mul_le_mul_left _ (cast_pos (Nat.succ_pos H))
  refine Rat.le_trans h ?_
  rw [show ((H.succ : Nat) : Rat) = ↑H + 1 by grind]
  exact bound

def levels : Nat := 32767
def rho : Rat := 138638/100000

theorem levels_cap : factor levels ≤ (↑levels+1) * rho := by
  have h := factor_cap levels
  have a := Rat.mul_le_mul_of_nonneg_left future_zero
    (by decide +kernel : (0:Rat) ≤ ↑levels + 1)
  exact Rat.le_trans h (Rat.le_trans (Rat.add_le_add_right.mpr a) (by decide +kernel))

/-- Every feasible comparison tree has a connected family of bounded blocks.
The bound is on harmonic potential, which accounts for path sharing. -/
theorem general_comparison (hp : 0 < H) (limit : factor H ≤ (↑H+1) * rho)
    (conn : Connected G) (valid : X ⊆ List.range G.n) (root : u ∈ X)
    {J : Tree} (tree : Builds G J.vertices J.edges) (cover : X ⊆ J.vertices) :
    ∃ bs : List Net, bs.length ≤ G.n ∧ (∀ A ∈ bs, Small G X H A) ∧
      Covers X bs.flatten ∧ total (phi G) bs ≤ rho * J.cost := by
  obtain ⟨v,ys,es,fork,vp,ep⟩ := fork_of_builds tree
  have all : X ⊆ ys := cover.trans vp.symm.subset
  have sub : es ⊆ G.oriented := ep.subset.trans tree.in_graph
  obtain ⟨w,f,_,ok,cost⟩ := fork_family conn valid hp fork sub
    ⟨_,all root,root⟩
  rw [total_perm Edge.weight ep] at cost
  have nn := Rat.mul_nonneg (factor_nn H) (length_nn G (v,w))
  have le : batchCost G H f ≤ (↑H+1)*(rho * J.cost) := by
    have h := Rat.mul_le_mul_of_nonneg_right limit J.nonneg
    rw [Rat.mul_assoc] at h
    apply Rat.le_trans _ h
    unfold Tree.cost
    grind
  obtain ⟨d,hd,cheap⟩ := at_most_mean (f := fun d => score G d (f d)) le
  have h : Fits G X H ys w es.length (H-d) (H-d+1) (f d) := ok d hd
  refine ⟨(f d).active :: (f d).done,?_,List.forall_mem_cons.mpr ⟨h.valid,h.closed⟩,?_,?_⟩
  · have len := length_subset tree.distinct (ys := List.range G.n)
      (fun v hv => List.mem_range.mpr (tree.valid v hv))
    rw [List.length_range,tree.count,← ep.length_eq] at len
    exact Nat.le_trans (Nat.succ_le_succ h.count) len
  · intro g hg a ha b hb
    exact (h.cover g hg a (all ha) ha).symm.trans (h.cover g hg b (all hb) hb)
  · have := reserve_nn G (f d).active (f d).trail d
    unfold score Cluster.cost at cheap
    rw [total]
    grind

theorem comparison (conn : Connected G) (valid : X ⊆ List.range G.n) (root : u ∈ X)
    {J : Tree} (tree : Builds G J.vertices J.edges) (cover : X ⊆ J.vertices) :
    ∃ bs : List Net, bs.length ≤ G.n ∧ (∀ A ∈ bs, Small G X levels A) ∧
      Covers X bs.flatten ∧ total (phi G) bs ≤ rho * J.cost :=
  general_comparison (by decide : 0 < levels) levels_cap conn valid root tree cover

end KMST.Steiner
