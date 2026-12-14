import KMST.Steiner.Merge

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance tuneOffset : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

variable {H z n m k : Nat} {c a b : Cluster} {vs ws : List Nat}

def offsets (H : Nat) := List.range (H+1)

def turn (H : Nat) : Nat → Nat
  | 0 => H
  | d+1 => d

def coeff (d : Nat) := credit d 0
def factor (H : Nat) := total coeff (offsets H)

theorem coeff_nn (d : Nat) : 0 ≤ coeff d := credit_nn _ _

theorem factor_nn (H : Nat) : 0 ≤ factor H := total_nonneg (fun i _ => coeff_nn i)

theorem sum_turn (H : Nat) (f : Nat → Rat) :
    total (fun i => f (turn H i)) (offsets H) = total f (offsets H) := by
  unfold offsets
  conv => lhs;rw [List.range_succ_eq_map,total,total_map]
  conv => rhs;rw [List.range_succ,total_append,total,total]
  simp only [turn,Rat.add_zero,Rat.add_comm]

theorem extra_sum (H : Nat) :
    total extra (offsets H) + extra H = 2 := by
  induction H with
  | zero => decide +kernel
  | succ H ih =>
    rw [offsets,List.range_succ,total_append,total,total,extra]
    unfold offsets at ih
    grind

theorem factor_cap (H : Nat) :
    factor H ≤ (↑H+1) * future 0 + 2 := by
  have eq : total (fun _ => future 0) (offsets H) = (↑H + 1) * future 0 := by
    induction H with
    | zero => simp [offsets,total];grind
    | succ H ih =>
      rw [offsets,List.range_succ,total_append,total,total]
      unfold offsets at ih
      grind
  unfold factor coeff credit
  rw [total_add,eq]
  have := extra_sum H
  have := (extra_bounds H).1
  grind

def At (G : Graph) (X : List Nat) (H : Nat) (vs : List Nat) (u n d : Nat) (c : Cluster) :=
  Fits G X H vs u n (H-d) (H-d+1) c

def score (G : Graph) (d : Nat) (c : Cluster) := c.cost G (credit d)

theorem promotion (conn : Connected G) (valid : X ⊆ List.range G.n) (hu : u < G.n)
    (pos : 0 < H) (inD : d ≤ H)
    (ha : Fits G X H vs u n (H-d) (H-d+2) a) (hb : Fits G X H ws u m (H-d) (H-d+2) b) :
    ∃ c, At G X H (vs ++ ws) u (n+m+1) (turn H d) c ∧
      score G (turn H d) c ≤ score G d a + score G d b := by
  obtain ⟨t,pick,bound⟩ := merge_bound G a b d
  have h := ha.combine hb (Nat.sub_le H d) pick
  cases d with
  | zero =>
    refine ⟨(merge a b t).close u,?_,?_⟩
    · simpa only [At,turn,Nat.sub_self] using h.close hu valid
    · cases H with
      | zero => omega
      | succ H => exact Rat.le_trans (close_bound h conn hu H) bound
  | succ d =>
    refine ⟨merge a b t,?_,bound⟩
    rw [At,turn,show H-d = H-(d+1)+1 by omega]
    exact { h with count := Nat.le.step h.count }

end KMST.Steiner
