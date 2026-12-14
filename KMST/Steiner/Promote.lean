import KMST.Steiner.Reserve
import KMST.Steiner.Physical

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance tunePromote : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

def unite (A B : Net) (p q : List Wire) (e : Wire) : Net :=
  ⟨e,p ++ q⟩ :: (A ++ B)

theorem promote (G : Graph) (d : Nat) (A B : Net) (p q : List Wire) (a : Wire) :
    let C := unite A B p q a
    2 * phi G C + reserve G (carry d) C p + reserve G (carry d) C q ≤
      2 * (phi G A + reserve G (credit d) A p + (phi G B + reserve G (credit d) B q)) := by
  dsimp only
  unfold phi reserve
  simp only [← total_mul,← total_add]
  apply sum_le
  intro e _
  let k := load (unite A B p q a) e
  have eq : k = load A e + load B e + if e ∈ p ∨ e ∈ q then 1 else 0 := by
    simp [k,load,unite,List.countP_cons,List.countP_append]
  have z := reserve_pair (n := load A e) (m := load B e) (i := e ∈ p) (j := e ∈ q) d
  dsimp only at z
  rw [← eq] at z
  have le := Rat.mul_le_mul_of_nonneg_right z (length_nn G e)
  simp only [k] at le
  split at le <;> split at le <;> simp only [*,↓reduceIte,Rat.add_mul,Rat.mul_assoc,
    Rat.zero_mul] at le ⊢ <;> grind

theorem reset_price (conn : Connected G) (hu : u < G.n) (ok : p ⊆ wires G)
    (path : Joins p u v) (d : Nat) (A : Net) :
    reserve G (credit (d+1)) [] [(u,v)] ≤ reserve G (carry 0) A p := by
  have compact : p ⊆ (wires G).filter (fun e => decide (e ∈ p)) :=
    fun _ he => List.mem_filter.mpr ⟨ok he,decide_eq_true he⟩
  have cheap := shortcut conn hu List.filter_sublist.subset (path.more compact)
  have price : reserve G (carry 0) A p =
      2 * total (lengthOf G) ((wires G).filter (fun e => decide (e ∈ p))) := by
    rw [total_filter,← total_mul]
    refine total_congr ?_
    intro e _
    simp only [carry,decide_eq_true_eq]
    split <;> grind
  have le := reserve_cons G (d+1) [] [] (u,v)
  rw [reserve_nil,Rat.zero_add] at le
  have h := Rat.mul_le_mul_of_nonneg_right (restart d) (length_nn G (u,v))
  change credit (d+1) 0 * lengthOf G (u,v) ≤ _ at h
  rw [price]
  exact Rat.le_trans le (Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left cheap (by decide +kernel)))

end KMST.Steiner
