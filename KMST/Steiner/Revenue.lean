import KMST.Steiner.Network

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

theorem usage (A B : Net) (G : Graph) :
    total (toll G A) B =
      total (fun e => (load B e : Rat) * (share (load A e) * lengthOf G e)) (wires G) := by
  unfold toll
  rw [sum_comm (fun (r : Request) (e : Wire) => if e ∈ r.path then share (load A e) * lengthOf G e else 0)]
  apply total_congr
  intro e _
  induction B with
  | nil => simp [total,load,Rat.zero_mul]
  | cons r rs ih =>
    rw [total,ih]
    simp only [load,List.countP_cons,decide_eq_true_eq]
    split <;> grind

theorem all_paid (G : Graph) (A : Net) : total (toll G A) A = rent G A := by
  rw [usage]
  refine total_congr ?_
  intro e _
  split
  · next h =>
    rw [← Rat.mul_assoc,Rat.mul_comm (load A e : Rat),charge h,Rat.one_mul]
  · next h =>
    rw [show load A e = 0 by omega];simp [Rat.zero_mul]

theorem toll_saving (perm : A.Perm (B ++ C)) :
    phi G B + total (toll G A) C ≤ phi G A := by
  unfold phi
  rw [usage,← total_add]
  refine sum_le ?_
  intro e _
  have eq : load A e = load B e + load C e :=
    (perm.countP_eq _).trans (load_append B C e)
  have save := savings (show load B e ≤ load A e by omega)
  have diff : (load A e : Rat) - ↑(load B e) = ↑(load C e) := by rw [eq];grind
  rw [diff] at save
  rw [← Rat.mul_assoc,← Rat.add_mul]
  exact Rat.mul_le_mul_of_nonneg_right save (length_nn _ _)

theorem drop_gain (new : Net) (perm : A.Perm (B ++ C)) :
    phi G (new ++ B) + total (toll G A) C ≤ phi G new + phi G A := by
  have h := toll_saving (G := G) perm
  have := phi_add G new B
  grind

theorem rent_le (G : Graph) (A : Net) : rent G A ≤ phi G A := by
  have h := toll_saving (G := G) (B := []) (C := A) (List.Perm.refl A)
  rw [all_paid] at h
  have := phi_nn G []
  grind

theorem phi_empty (G : Graph) : phi G [] = 0 :=
  total_zero (by intro e _;simp [harm,load,Rat.zero_mul])

theorem phi_single (mem : e ∈ wires G) :
    phi G [⟨(u,v),[e]⟩] = lengthOf G e := by
  have one : harm 1 = 1 := by decide +kernel
  let f (a : Wire) := harm (load [⟨(u,v),[e]⟩] a) * lengthOf G a
  have eq : f e = lengthOf G e := by simp [f,load,List.countP_cons,one,Rat.one_mul]
  have z : total f ((wires G).erase e) = 0 := by
    refine total_zero ?_
    intro a ha
    have ne : a ≠ e := by
      intro he
      rw [he] at ha
      exact (wires_unique G).not_mem_erase ha
    simp [f,load,List.countP_cons,ne,harm,Rat.zero_mul]
  have same := total_perm f (List.perm_cons_erase mem)
  rw [total,z,eq,Rat.add_zero] at same
  exact same

end KMST.Steiner
