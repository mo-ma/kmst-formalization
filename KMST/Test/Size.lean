import KMST.Test.Skip

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! List sizes for a single route computation. These estimates include
all unsuccessful transitions before reduction. -/
namespace KMST.Test

theorem flat_bound {α β : Type} {f : α → List β} {n : Nat} (xs : List α)
    (le : ∀ a ∈ xs, (f a).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp le
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih tail) head

def capacity (n m : Nat) := n * (n * (n+1)^m)
def states (n m : Nat) := (capacity n m + 1)^window

theorem blocks_bound (q : Scale) (G : Graph) :
    (blocks q G).length ≤ capacity G.n q.cap := by
  unfold blocks
  apply Nat.le_trans (List.length_filter_le _ _)
  have val : (words (List.range G.n) (min G.n q.cap)).length ≤ (G.n+1)^q.cap := by
    apply Nat.le_trans (words_size _ _)
    rw [List.length_range]
    exact Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _)
  unfold capacity
  apply Nat.le_trans (flat_bound _ (n := G.n * (G.n+1)^q.cap) ?_)
  · rw [List.length_range];exact Nat.le_refl _
  intro v _
  apply Nat.le_trans (flat_bound _ (n := (G.n+1)^q.cap) ?_)
  · rw [List.length_range];exact Nat.le_refl _
  intro w _
  rw [List.length_map]
  exact val

theorem keys_bound (q : Scale) (G : Graph) :
    (keys q G).length ≤ states G.n q.cap := by
  apply Nat.le_trans (words_size _ _)
  exact Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.min_le_right _ _))
    (Nat.pow_le_pow_left (Nat.succ_le_succ (blocks_bound q G)) _)

theorem layers_bound (q : Scale) (G : Graph) (y n : Nat) :
    (layers q G y n).length ≤ states G.n q.cap := by
  cases n with
  | zero => exact Nat.pow_pos (Nat.succ_pos _)
  | succ n => exact Nat.le_trans (List.length_filterMap_le _ _) (keys_bound q G)

theorem transitions_bound (q : Scale) (G : Graph) (y n : Nat) :
    ((layers q G y n).flatMap (prepend q G)).length ≤
      states G.n q.cap * (capacity G.n q.cap + 1) := by
  apply Nat.le_trans (flat_bound _ (n := capacity G.n q.cap + 1) ?_)
    (Nat.mul_le_mul_right _ (layers_bound q G y n))
  intro bs _
  rw [prepend,List.length_cons,List.length_map]
  exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) (blocks_bound q G))

end KMST.Test
