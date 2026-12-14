import KMSTRAM.Sum

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Search
set_option autoImplicit false

def form (p : Form) := Data.pair (fraction p.base) (fraction p.slope)

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {f g : ι → Form} {a : ι → Rat} {n : ι → Nat}

theorem Fast.cast (h : Fast src x (fun i => .atom (n i))) (cap : Bound src n) :
    Fraction src x (fun i => (n i : Rat)) :=
  Fraction.of_parts (Signed.nat (h.fromSmall cap)) (.const _ _ 1)
    (by intro i;simp) (by intro i;simp)

theorem Fast.eval (p : Fast src x (fun i => form (f i))) (t : Fraction src x a)
    (s : Space src x) : Fraction src x (fun i => (f i).eval (a i)) :=
  (p.fst.price s).add ((p.snd.price s).mul t)

theorem Fast.plusForm (p : Fast src x (fun i => form (f i)))
    (q : Fast src x (fun i => form (g i))) (s : Space src x) :
    Fast src x (fun i => form ((f i).plus (g i))) :=
  ((p.fst.price s).add (q.fst.price s)).run.pair ((p.snd.price s).add (q.snd.price s)).run

theorem Fast.minusForm (p : Fast src x (fun i => form (f i)))
    (q : Fast src x (fun i => form (g i))) (s : Space src x) :
    Fast src x (fun i => form ((f i).minus (g i))) :=
  ((p.fst.price s).sub (q.fst.price s)).run.pair ((p.snd.price s).sub (q.snd.price s)).run

theorem Fast.halfForm (p : Fast src x (fun i => form (f i))) (s : Space src x) :
    Fast src x (fun i => form (f i).half) :=
  ((p.fst.price s).div (.const _ _ 2)).run.pair ((p.snd.price s).div (.const _ _ 2)).run

theorem Fast.timesForm (p : Fast src x (fun i => form (f i)))
    (k : Fast src x (fun i => .atom (n i))) (cap : Bound src n) (s : Space src x) :
    Fast src x (fun i => form ((f i).times (n i))) :=
  ((p.fst.price s).mul (k.cast cap)).run.pair ((p.snd.price s).mul (k.cast cap)).run

theorem Fast.negForm (p : Fast src x (fun i => form (f i))) (s : Space src x) :
    Fast src x (fun i => form (f i).neg) :=
  (p.fst.price s).neg.run.pair (p.snd.price s).neg.run

end KMST.RAM
