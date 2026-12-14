import KMSTRAM.Compare

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

variable {ι α : Type} {src : ι → List Nat} {x : ι → Data} {a b : ι → Nat}

abbrev Positions (a : ι → Nat) := Steps (fun i => width (a i))
def high (a : ι → Nat) (j : Positions a) := cut (a j.1) j.2.val

theorem high_le (a : ι → Nat) (j : Positions a) : high a j ≤ a j.1 := cut_le _ _

theorem Bound.width_plus (ca : Bound src (fun i => width (a i)))
    (cb : Bound src (fun i => width (b i))) :
    Bound src (fun i => width (a i + b i)) :=
  ((ca.add cb).add (Bound.const _ 1)).mono (fun _ => width_add _ _)

theorem Bound.width_mul (ca : Bound src (fun i => width (a i)))
    (cb : Bound src (fun i => width (b i))) :
    Bound src (fun i => width (a i * b i)) :=
  (ca.add cb).mono (fun _ => RAM.width_mul _ _)

theorem Bound.smaller (ca : Bound src (fun i => width (a i))) (le : ∀ i, b i ≤ a i) :
    Bound src (fun i => width (b i)) := ca.mono (fun i => width_mono (le i))

theorem Fast.byDigits (h : Fast src x (fun i => wide (a i)))
    (cap : Bound src (fun i => RAM.width (a i))) (d : α → Data) (f : ι → Nat → α)
    (init : Fast src x (fun i => d (f i 0)))
    (join : Fast (fun j : Positions a => src j.1)
      (fun j => .pair (x j.1) (.pair (wide (high a j)) (d (f j.1 (high a j / 2)))))
      (fun j => d (f j.1 (high a j)))) :
    Fast src x (fun i => d (f i (a i))) := by
  let s i k := Data.pair (x i) (wide (cut (a i) k))
  let t i k := d (f i (cut (a i) k))
  refine h.width.recurse cap s t ((Fast.id _ _).pair h) ?_ ?_ ?_
  · have env := Fast.id (fun j : Positions a => src j.1)
      (fun j => .pair (x j.1) (wide (high a j)))
    exact env.fst.pair env.snd.halfLow.snd
  · have env := Fast.id src (fun i => s i (RAM.width (a i)))
    refine (env.fst.comp init).congr ?_
    intro i
    rw [show t i (RAM.width (a i)) = _ from rfl]
    unfold t
    rw [cut_zero (Nat.le_refl _)]
  · have env := Fast.id (fun j : Positions a => src j.1)
      (fun j => .pair (s j.1 j.2.val) (t j.1 (j.2.val+1)))
    exact (env.fst.fst.pair (env.fst.snd.pair env.snd)).comp join

theorem times_bit (n y : Nat) :
    (if n%2 = 0 then 2*(n/2*y) else 2*(n/2*y)+y) = n*y := by
  have h : n*y = (2*(n/2)+n%2)*y := congrArg (·*y) (by omega : n=2*(n/2)+n%2)
  rw [Nat.add_mul,Nat.mul_assoc] at h
  split
  · next e => simpa [e] using h.symm
  · next e => simpa [show n%2=1 by omega] using h.symm

theorem Fast.times (l : Fast src x (fun i => wide (a i)))
    (r : Fast src x (fun i => wide (b i)))
    (ca : Bound src (fun i => RAM.width (a i))) (cb : Bound src (fun i => RAM.width (b i))) :
    Fast src x (fun i => wide (a i*b i)) := by
  refine l.byDigits ca wide (fun i n => n*b i)
    ((Fast.fixed _ _ (wide 0)).congr (by simp)) ?_
  let ix (j : Positions a) := j.1
  let raw (j : Positions a) := src j.1
  let env (j : Positions a) := Data.pair (x j.1)
    (.pair (wide (high a j)) (wide (high a j/2*b j.1)))
  have arg := Fast.id raw env
  have value := arg.fst.comp (r.pull ix)
  have partialSize : Bound raw (fun j => RAM.width (high a j/2*b j.1)) :=
    ((ca.width_mul cb).pull ix).smaller (fun j => Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.div_le_self _ _) (high_le a j)))
  have double := arg.snd.snd.double partialSize
  have size : Bound raw (fun j => RAM.width (2*(high a j/2*b j.1))) :=
    (Bound.const raw (RAM.width 2)).width_mul partialSize
  have more := double.plus value size (cb.pull ix)
  refine (arg.snd.fst.halfLow.fst.choose double more).congr ?_
  intro j
  have := congrArg wide (times_bit (high a j) (b j.1))
  split <;> split at this <;> first | exact this | contradiction

end KMST.RAM
