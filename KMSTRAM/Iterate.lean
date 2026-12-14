import KMSTRAM.Rules

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open WordRAM Bit
set_option autoImplicit false

theorem Chain.snoc {w b n : Nat} {c : Code} {x y z : Data}
    (h : Chain w c b n x y) (step : Computes w c y z b) : Chain w c b (n+1) x z := by
  induction h with
  | nil => exact .step step (.nil _)
  | step a _ ih => exact .step a (ih step)

theorem Chain.trace {w b n : Nat} {c : Code} (s : Nat → Data)
    (step : ∀ j < n, Computes w c (s j) (s (j+1)) b) : Chain w c b n (s 0) (s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    exact (ih (fun j hj => step j (by omega))).snoc (step n (by omega))

variable {ι : Type} {src : ι → List Nat} {x y : ι → Data} {n : ι → Nat}

abbrev Steps (n : ι → Nat) := (i : ι) × Fin (n i)

theorem Fast.loop (count : Fast src x (fun i => .atom (n i))) (cap : Bound src n)
    (s : ι → Nat → Data)
    (init : Fast src x (fun i => s i 0))
    (step : Fast (fun j : Steps n => src j.1)
      (fun j => s j.1 j.2.val) (fun j => s j.1 (j.2.val+1))) :
    Fast src x (fun i => s i (n i)) := by
  obtain ⟨c,p,hp,one⟩ := step
  obtain ⟨q,hq,le⟩ := cap
  have time := ((hp.add (Poly.fixed 7)).mul hq).add (Poly.fixed 15)
  refine (count.pair init).comp ⟨c.repeat,_,(time.add hp).add hq,?_⟩
  intro i w base room
  have bound := le i
  have path : Chain w c (p (bits (src i))) (n i) (s i 0) (s i (n i)) := by
    apply Chain.trace
    intro j hj
    exact one ⟨i,⟨j,hj⟩⟩ w base (by dsimp;omega)
  refine (path.compute (by omega)).mono ?_
  have mul := Nat.mul_le_mul_left (p (bits (src i))+7) bound
  omega

theorem Fast.iterate {α : Type} (count : Fast src x (fun i => .atom (n i)))
    (cap : Bound src n) (enc : α → Data) (s : ι → Nat → α)
    (init : Fast src x (fun i => enc (s i 0)))
    (step : Fast (fun j : Steps n => src j.1)
      (fun j => .pair (x j.1) (enc (s j.1 j.2.val)))
      (fun j => enc (s j.1 (j.2.val+1)))) :
    Fast src x (fun i => enc (s i (n i))) := by
  have h := count.loop cap (fun i j => .pair (x i) (enc (s i j)))
    ((Fast.id src x).pair init) (((Fast.id _ _).fst).pair step)
  exact h.snd

end KMST.RAM
