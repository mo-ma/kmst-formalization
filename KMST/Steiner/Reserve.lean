import KMST.Steiner.Revenue

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance tuneReserve : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

/-- Cost still reserved for a branch that may be reused by an ancestor. -/
def credit (d n : Nat) := future n + extra d

def carry : Nat → Nat → Rat
  | 0, _ => 2
  | d+1, n => credit d n

def reserve (G : Graph) (f : Nat → Rat) (A : Net) (p : List Wire) :=
  total (fun e => if e ∈ p then f (load A e) * lengthOf G e else 0) (wires G)

theorem credit_nn (d n : Nat) : 0 ≤ credit d n := by
  have := future_nn n
  have := (extra_bounds d).1
  unfold credit
  grind

theorem reserve_nn (G : Graph) (A : Net) (p : List Wire) (d : Nat) :
    0 ≤ reserve G (credit d) A p := by
  apply total_nonneg
  intro e _
  split
  · exact Rat.mul_nonneg (credit_nn _ _) (length_nn G e)
  · exact Rat.le_refl

theorem reserve_nil (G : Graph) (f : Nat → Rat) (A : Net) : reserve G f A [] = 0 :=
  total_zero (by simp)

theorem credit_step (n d : Nat) :
    share (n+1) + carry d (n+1) / 2 ≤ credit d n := by
  have := future_step n
  cases d with
  | zero =>
    have := future_nn (n+1)
    rw [carry,credit,extra]
    grind
  | succ d =>
    rw [carry,credit,credit,extra]
    grind

theorem credit_dec {n m : Nat} (d : Nat) (le : n ≤ m) : credit d m ≤ credit d n :=
  Rat.add_le_add_right.mpr (future_discount le)

theorem reserve_cons (G : Graph) (d : Nat) (A : Net) (p : List Wire) (a : Wire) :
    reserve G (credit d) A (a :: p) ≤
      reserve G (credit d) A p + credit d 0 * lengthOf G a := by
  let f (e : Wire) := credit d (load A e) * lengthOf G e
  have single (xs : List Wire) (nd : xs.Nodup) :
      total (fun e => if e = a then f e else 0) xs ≤ credit d 0 * lengthOf G a := by
    by_cases h : a ∈ xs
    · have z : total (fun e => if e = a then f e else 0) (xs.erase a) = 0 := by
        refine total_zero ?_
        intro e he
        exact if_neg (fun eq => nd.not_mem_erase (eq ▸ he))
      rw [total_perm _ (List.perm_cons_erase h),total,z,if_pos rfl,Rat.add_zero]
      exact Rat.mul_le_mul_of_nonneg_right (credit_dec _ (Nat.zero_le _)) (length_nn _ _)
    · have z : total (fun e => if e = a then f e else 0) xs = 0 :=
        by
          refine total_zero ?_
          intro e he
          exact if_neg (fun (eq : e = a) => h (eq ▸ he))
      rw [z]
      exact Rat.mul_nonneg (credit_nn _ _) (length_nn _ _)
  refine Rat.le_trans ?_ (Rat.add_le_add_left.mpr (single _ (wires_unique G)))
  unfold reserve
  rw [← total_add]
  refine sum_le ?_
  intro e _
  have := Rat.mul_nonneg (credit_nn d (load A e)) (length_nn G e)
  simp only [List.mem_cons,f]
  split <;> split <;> split <;> grind

theorem reserve_pair {n m : Nat} {i j : Prop} [Decidable i] [Decidable j] (d : Nat) :
    let k := n + m + if i ∨ j then 1 else 0
    2 * harm k + (if i then carry d k else 0) + (if j then carry d k else 0) ≤
      2 * (harm n + (if i then credit d n else 0) +
        (harm m + (if j then credit d m else 0))) := by
  have splitCost := harm_split n m
  have lh := credit_dec d (Nat.le_add_right n m)
  have rh := credit_dec d (Nat.le_add_left m n)
  have move := credit_step (n+m) d
  have pos := share_nn (n+m+1)
  have add : harm (n+m+1) = harm (n+m) + share (n+m+1) := rfl
  by_cases hi : i <;> by_cases hj : j <;> simp only [hi,hj,or_true,true_or,false_or,
    ↓reduceIte,Nat.add_zero] <;> grind

end KMST.Steiner
