import KMST.Steiner.Offset

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance tuneSchedule : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

variable {H z n m k : Nat} {c a b : Cluster} {vs ws : List Nat}

def batchCost (G : Graph) (H : Nat) (f : Nat → Cluster) :=
  total (fun d => score G d (f d)) (offsets H)

def Family (G : Graph) (X : List Nat) (H : Nat) (vs : List Nat) (u n : Nat) (W : Rat) :=
  ∃ (v : Nat) (f : Nat → Cluster), v < G.n ∧ (∀ d ≤ H, At G X H vs v n d (f d)) ∧
    batchCost G H f + factor H * lengthOf G (u,v) ≤ factor H * W

theorem self_free (conn : Connected G) (hu : u < G.n) : lengthOf G (u,u) = 0 :=
  Rat.le_antisymm ((Metric.shortest conn hu hu).2.2 _ (.stay u)) (length_nn _ _)

theorem batch_rotate {f g : Nat → Cluster} {x y : Rat}
    (bound : ∀ d ≤ H,
      ∃ c, At G X H vs u n (turn H d) c ∧
        score G (turn H d) c ≤ score G d (f d) + score G d (g d) + coeff d * (x+y)) :
    ∃ s, (∀ d ≤ H, At G X H vs u n d (s d)) ∧
      batchCost G H s ≤ batchCost G H f + batchCost G H g + factor H * (x+y) := by
  have choice (d : Nat) : ∃ c, d ≤ H →
      At G X H vs u n (turn H d) c ∧
        score G (turn H d) c ≤ score G d (f d) + score G d (g d) + coeff d * (x+y) := by
    by_cases hd : d ≤ H
    · obtain ⟨c,h⟩ := bound d hd
      exact ⟨c,fun _ => h⟩
    · exact ⟨f d,fun h => (hd h).elim⟩
  let out (i : Nat) := (choice i).choose
  let s (d : Nat) := out (if d = H then 0 else d+1)
  have eq (d : Nat) (hd : d ≤ H) : s (turn H d) = Classical.choose (choice d) := by
    unfold s
    apply congrArg out
    cases d with
    | zero => simp [turn]
    | succ d => rw [turn,if_neg (by omega)]
  refine ⟨s,?_,?_⟩
  · intro d hd
    have sub : (if d = H then 0 else d+1) ≤ H := by split <;> omega
    have back : turn H (if d = H then 0 else d+1) = d := by
      split
      · next h => exact h.symm
      · rfl
    have ok := ((choice _).choose_spec sub).1
    exact Eq.mp (congrArg (fun a => At G X H vs u n a (s d)) back) ok
  · unfold batchCost factor
    rw [← sum_turn H (fun d => score G d (s d)),Rat.mul_comm (total coeff _),
      ← total_mul,← total_add,← total_add]
    apply sum_le
    intro d hd
    have le := Nat.le_of_lt_succ (List.mem_range.mp hd)
    rw [eq d le,Rat.mul_comm (x+y)]
    exact ((choice _).choose_spec le).2

theorem via_edge (conn : Connected G) {t : Edge} (ht : t ∈ G.oriented) (hv : v < G.n) :
    lengthOf G (t.u,v) ≤ t.weight + lengthOf G (t.v,v) := by
  obtain ⟨l,r⟩ := Graph.oriented_bounds ht
  exact (Metric.shortest conn l hv).2.2 _ (Walk.step ht (Metric.shortest conn r hv).1)

theorem Family.mergeBoth {L R : Rat} {t : Edge} (conn : Connected G)
    (valid : X ⊆ List.range G.n) (pos : 0 < H) (ht : t ∈ G.oriented)
    (l : Family G X H vs t.u n L) (r : Family G X H ws t.v m R) :
    Family G X H (vs ++ ws) t.u (n+m+1) (t.weight + (L+R)) := by
  obtain ⟨v,f,hv,left,cl⟩ := l
  obtain ⟨w,g,hw,right,cr⟩ := r
  obtain ⟨hu,_⟩ := Graph.oriented_bounds ht
  have per (d : Nat) (hd : d ≤ H) :
      ∃ c, At G X H (vs ++ ws) t.u (n+m+1) (turn H d) c ∧
        score G (turn H d) c ≤ score G d (f d) + score G d (g d) +
          coeff d * (lengthOf G (t.u,v) + lengthOf G (t.u,w)) := by
    obtain ⟨c,h,le⟩ := promotion conn valid hu pos hd
      (Fits.raise (left d hd) hu hv) (Fits.raise (right d hd) hu hw)
    refine ⟨c,h,?_⟩
    have := raise_bound G d t.u v (f d)
    have := raise_bound G d t.u w (g d)
    unfold score at *
    unfold coeff
    grind
  obtain ⟨s,ok,cost⟩ := batch_rotate per
  refine ⟨t.u,s,hu,ok,?_⟩
  rw [self_free conn hu]
  have := Rat.mul_le_mul_of_nonneg_left (via_edge conn ht hw) (factor_nn H)
  grind

end KMST.Steiner
