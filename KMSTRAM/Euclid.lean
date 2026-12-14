import KMSTRAM.Divide

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Bit
set_option autoImplicit false

theorem half_remainder {a b : Nat} (pos : 0 < b) (le : b ≤ a) :
    width (a%b) < width a := by
  have small := Nat.mod_lt a pos
  have low : a%b ≤ a/2 := by
    by_cases h : b ≤ a/2
    · omega
    rw [Nat.mod_eq_sub_mod le]
    exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  rw [width_succ (show a ≠ 0 by omega)]
  exact Nat.lt_succ_of_le (width_mono low)

structure Division (p : Nat → Nat) where
  input : List Nat
  a : Nat
  b : Nat
  left : width a ≤ p (bits input)
  right : width b ≤ p (bits input)

namespace Division
variable {p : Nat → Nat}

def rank (d : Division p) := width d.a + width d.b + if d.a < d.b then 1 else 0
def test (d : Division p) := width d.b
def payload (d : Division p) := Data.pair (wide d.a) (wide d.b)
def answer (d : Division p) := Data.pair (wide (d.a.gcd d.b)) (wide 0)

abbrev Active (p : Nat → Nat) := {d : Division p // d.test ≠ 0}

theorem positive (d : Active p) : 0 < d.val.b :=
  Nat.pos_of_ne_zero (fun h => d.property (width_eq_zero.mpr h))

def step (d : Active p) : Division p :=
  ⟨d.val.input,d.val.b,d.val.a%d.val.b,d.val.right,
    Nat.le_trans (width_mono (Nat.mod_le _ _)) d.val.left⟩

theorem decrease (d : Active p) : (step d).rank < d.val.rank := by
  have lt := Nat.mod_lt d.val.a (positive d)
  unfold rank step
  dsimp
  rw [if_neg (by omega : ¬ d.val.b < d.val.a%d.val.b)]
  split
  · have := width_mono (Nat.mod_le d.val.a d.val.b);omega
  · next h => have := half_remainder (positive d) (Nat.le_of_not_lt h);omega

theorem run (hp : Poly p) :
    Fast (@input p) (fun d => .pair (.atom d.test) d.payload) answer := by
  have ca : Bound (@input p) (fun d => width d.a) := ⟨p,hp,left⟩
  have cb : Bound (@input p) (fun d => width d.b) := ⟨p,hp,right⟩
  refine Fast.untilZero test payload answer rank
    (((ca.add cb).add (Bound.const _ 1)).mono (by intro d;unfold rank;split <;> omega))
    ?_ step (fun _ => rfl) ?_ decrease ?_
  · intro d h
    have eq : d.b = 0 := width_eq_zero.mp h
    simp [payload,answer,eq]
  · intro d
    have eq : d.val.b.gcd (d.val.a % d.val.b) = d.val.a.gcd d.val.b := by
      rw [Nat.gcd_comm d.val.b,← Nat.gcd_rec,Nat.gcd_comm]
    simp [answer,step,eq]
  let ix (j : Active p) := j.val
  have env := Fast.id (fun j : Active p => j.val.input)
    (fun j => .pair (.atom j.val.test) (.pair (wide j.val.a) (wide j.val.b)))
  have division := env.snd.fst.divMod env.snd.snd (ca.pull ix) (cb.pull ix) positive
  unfold qr at division
  exact division.snd.width.pair (env.snd.snd.pair division.snd)

end Division

theorem Fast.gcd {ι : Type} {src : ι → List Nat} {x : ι → Data} {a b : ι → Nat}
    (l : Fast src x (fun i => wide (a i))) (r : Fast src x (fun i => wide (b i)))
    (ca : Bound src (fun i => RAM.width (a i))) (cb : Bound src (fun i => RAM.width (b i))) :
    Fast src x (fun i => wide ((a i).gcd (b i))) := by
  obtain ⟨p,hp,le⟩ := ca.add cb
  let d (i : ι) : Division p := ⟨src i,a i,b i,Nat.le_trans (Nat.le_add_right _ _) (le i),
    Nat.le_trans (Nat.le_add_left _ _) (le i)⟩
  have computation := (r.width.pair (l.pair r)).comp ((Division.run hp).pull d)
  unfold Division.answer at computation
  exact computation.fst

end KMST.RAM
