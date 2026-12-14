import KMST.Param.Input

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Bounds for canonical rational encodings. A shared integer scale is
allowed to be nonminimal. Passing to the reduced fraction cannot enlarge
either word. -/
namespace KMST.Bit
open Param Growth

def Small (n : Nat) (x : Rat) := x.num.natAbs ≤ 2^n ∧ x.den ≤ 2^n

variable {n m D B : Nat} {x y : Rat}

theorem log_le (h : m ≤ 2^n) : m.log2 ≤ n := by
  by_cases z : m = 0
  · simp [z]
  have le := (Nat.le_log2 (n := 2^n) (by exact Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr
    (Nat.le_trans (Nat.log2_self_le z) h)
  rw [Nat.log2_two_pow] at le
  exact le

theorem Small.width (h : Small n x) : Param.width x ≤ 2*(n+1) := by
  have := log_le h.1
  have := log_le h.2
  unfold Param.width;omega

theorem Small.zero (n : Nat) : Small n 0 := by
  exact ⟨Nat.zero_le _,Nat.pow_pos (by decide)⟩

theorem Small.one (n : Nat) : Small n 1 :=
  ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide)⟩

theorem Small.mono (small : Small n x) (le : n ≤ m) : Small m x :=
  let a := Nat.pow_le_pow_right (by decide : 0 < 2) le
  ⟨Nat.le_trans small.1 a,Nat.le_trans small.2 a⟩

theorem of_div {u d : Int} (eq : Rat.divInt u d = x)
    (a : u.natAbs ≤ 2^n) (b : d.natAbs ≤ 2^n) : Small n x := by
  by_cases z : d = 0
  · rw [z,Rat.divInt_zero] at eq;rw [← eq];exact .zero _
  cases x with
  | mk' x y nz red =>
    obtain ⟨q,pos,rfl,rfl⟩ := Rat.divInt_num_den z eq
    rw [Int.natAbs_mul] at a
    rw [Int.natAbs_mul,Int.natAbs_natCast] at b
    have hq : 0 < q.natAbs := by omega
    exact ⟨Nat.le_trans (Nat.le_mul_of_pos_right _ hq) a,
      Nat.le_trans (Nat.le_mul_of_pos_right _ hq) b⟩

theorem from_word (w : Word D B x) (pos : 0 < D)
    (den : D ≤ 2^n) (num : B ≤ 2^n) : Small n x := by
  obtain ⟨z,eq,sm⟩ := w
  apply of_div (d := D) (u := z) _ (Nat.le_trans sm num) (by simpa using den)
  rw [Rat.divInt_eq_div,Rat.intCast_natCast,← eq]
  have := Rat.natCast_pos.mpr pos
  exact Rat.mul_div_cancel (by grind)

theorem Small.neg (a : Small n x) : Small n (-x) := by
  simpa [Small] using a

theorem Small.inv (a : Small n x) : Small n x⁻¹ := by
  exact of_div ((Rat.inv_divInt x.num x.den).symm.trans
    (congrArg (fun t : Rat => t⁻¹) (Rat.num_divInt_den _))) (by simpa using a.2) a.1

theorem Small.mul (a : Small n x) (b : Small m y) : Small (n+m) (x*y) := by
  refine of_div ((Rat.divInt_mul_divInt x.num y.num (d₁ := x.den) (d₂ := y.den)).symm.trans
    (by rw [Rat.num_divInt_den,Rat.num_divInt_den])) ?_ ?_
  · rw [Int.natAbs_mul,Nat.pow_add];exact Nat.mul_le_mul a.1 b.1
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.pow_add]
    exact Nat.mul_le_mul a.2 b.2

theorem Small.div (a : Small n x) (b : Small m y) : Small (n+m) (x/y) := by
  rw [Rat.div_def];exact a.mul b.inv

theorem Small.add (a : Small n x) (b : Small m y) : Small (n+m+1) (x+y) := by
  have w := ((Word.self x).widen y.den).plus
    (show Word (x.den*y.den) (y.num.natAbs*x.den) y by
      rw [Nat.mul_comm x.den];exact (Word.self _).widen _)
  apply from_word w (Nat.mul_pos x.den_pos y.den_pos)
  · rw [Nat.pow_succ,Nat.pow_add]
    have := Nat.mul_le_mul a.2 b.2;omega
  · rw [Nat.pow_succ,Nat.pow_add,Nat.mul_comm y.num.natAbs]
    have := Nat.mul_le_mul a.1 b.2
    have := Nat.mul_le_mul a.2 b.1
    omega

theorem Small.sub (a : Small n x) (b : Small m y) : Small (n+m+1) (x-y) := by
  rw [show x-y=x+(-y) by grind];exact a.add b.neg

theorem Small.pow (a : Small n x) (k : Nat) : Small (n*k) (x^k) := by
  induction k with
  | zero => rw [Rat.pow_zero];exact .one _
  | succ k ih => rw [Rat.pow_succ,Nat.mul_succ];exact ih.mul a

theorem Small.sum {α : Type} {xs : List α} {f : α → Rat} (h : ∀ x ∈ xs, Small n (f x)) :
    Small ((n+1)*xs.length) (total f xs) := by
  induction xs with
  | nil => exact .zero _
  | cons a xs ih =>
    obtain ⟨head,all⟩ := List.forall_mem_cons.mp h
    rw [total,List.length_cons,Nat.mul_succ]
    exact (head.add (ih all)).mono (by omega)

/-- A rational fixed at program-construction time has a constant
precision bound independent of the encoded graph. -/
def storage (a : Rat) := a.num.natAbs + a.den

theorem stored (a : Rat) : Small (storage a) a := by
  have h : storage a < 2^(storage a) := Nat.lt_two_pow_self
  unfold Small
  unfold storage at *
  omega
end KMST.Bit
