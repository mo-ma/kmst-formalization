import KMSTRAM.Stack
import KMSTRAM.Count

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

theorem width_eq_zero {n : Nat} : width n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_cases z : n = 0
    · exact z
    rw [width_succ z] at h;omega
  · rintro rfl;exact width_zero

theorem width_mono {m n : Nat} (h : m ≤ n) : width m ≤ width n :=
  width_le (Nat.lt_of_le_of_lt h (width_lt n))

theorem width_add (m n : Nat) : width (m+n) ≤ width m + width n + 1 := by
  apply width_le
  rw [Nat.pow_succ]
  have a := Nat.lt_of_lt_of_le (width_lt m)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (width m) (width n)))
  have b := Nat.lt_of_lt_of_le (width_lt n)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left (width n) (width m)))
  omega

theorem width_mul (m n : Nat) : width (m*n) ≤ width m + width n := by
  apply width_le
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (width_lt m) (width_lt n)

theorem binary_push {b : Nat} (n : Nat) (h : b < 2) :
    binary (2*n+b) = if width n+b = 0 then [] else b :: binary n := by
  split
  · next hz =>
    have eq := width_eq_zero.mp (show width n = 0 by omega)
    simp [eq,show b = 0 by omega]
  · next nz =>
    have nonzero : 2*n+b ≠ 0 := by
      intro bad
      have := width_eq_zero.mpr (show n = 0 by omega)
      omega
    rw [binary_pos nonzero,show (2*n+b)%2 = b by omega,show (2*n+b)/2 = n by omega]

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {u v : ι → Nat}

theorem Fast.width (h : Fast src x (fun i => wide (u i))) :
    Fast src x (fun i => .atom (RAM.width (u i))) := by
  unfold wide at h;exact h.length

theorem Fast.halfLow (h : Fast src x (fun i => wide (u i))) :
    Fast src x (fun i => .pair (.atom (u i%2)) (wide (u i/2))) := by
  refine h.width.split ?_ ?_
  · let J := {i // RAM.width (u i) ≠ 0}
    have pos := h.pull (fun j : J => j.val)
    have l : Fast (fun j : J => src j.val) (fun j => x j.val)
        (fun j => row Data.atom (u j.val%2 :: binary (u j.val/2))) := by
      refine pos.congr ?_
      intro j
      rw [wide,binary_pos (show u j.val ≠ 0 from fun z => j.property (width_eq_zero.mpr z))]
    exact l.uncons
  · let J := {i // RAM.width (u i) = 0}
    refine (Fast.fixed (fun j : J => src j.val) (fun j => x j.val)
      (.pair (.atom 0) (wide 0))).congr ?_
    intro j
    rw [width_eq_zero.mp j.property]

theorem Fast.push (h : Fast src x (fun i => wide (u i)))
    (digit : Fast src x (fun i => .atom (v i)))
    (cap : Bound src (fun i => RAM.width (u i))) (bit : ∀ i, v i < 2) :
    Fast src x (fun i => wide (2*u i + v i)) := by
  have flag := h.width.add digit cap ((Bound.const _ 2).mono (fun i => Nat.le_of_lt (bit i)))
  have list := Fast.cons (xs := fun i => binary (u i)) (e := Data.atom) (a := v) digit h cap
  refine (flag.choose (Fast.nil _ _ Data.atom) list).congr ?_
  intro i
  rw [wide,binary_push _ (bit i)]
  split <;> rfl

theorem Fast.double (h : Fast src x (fun i => wide (u i)))
    (cap : Bound src (fun i => RAM.width (u i))) :
    Fast src x (fun i => wide (2*u i)) :=
  h.push (Fast.const _ _ 0) cap (fun _ => by decide)

end KMST.RAM
