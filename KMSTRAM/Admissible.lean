import KMSTRAM.Stream

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {a b : ι → Tree} {f g : ι → Edge} {cs : ι → List Site} {c : ι → Site}
  {m : ι → Closure.Move}

open Closure

theorem Fast.internal (h : Fast src x (fun j => siteData (n j) (c j)))
    (cap : Bound src n) (key : Fast src x (fun j => edge (f j)))
    (valid : ∀ j, (f j).u < n j ∧ (f j).v < n j) :
    Decides src x (fun j => Growth.internal (c j).side (f j)) :=
  ((h.testSide cap key.fst (fun j => (valid j).1)).and
    (h.testSide cap key.snd.fst (fun j => (valid j).2))).congr (by simp [Growth.internal])

theorem Fast.onShore (b : Fast src x (fun j => tree (a j)))
    (key : Fast src x (fun j => edge (f j))) (v : Fast src x (fun j => .atom (k j))) (s : Space src x) :
    Decides src x (fun j => Closure.shore (a j) (f j) (k j)) := by
  have l := b.shore key s
  exact (Decides.mem v l (l.len s)).congr (by simp [shore_eq,mark])

theorem Decides.diff {P Q : ι → Bool} (p : Decides src x (fun j => P j))
    (q : Decides src x (fun j => Q j)) :
    Decides src x (fun j => P j ≠ Q j) :=
  ((p.and q.neg).or (p.neg.and q)).congr (by
    intro j
    cases P j <;> cases Q j <;> simp)

theorem Fast.admissible (h : Fast src x (fun j => tree (a j)))
    (l : Fast src x (fun j => row (siteData (n j)) (cs j)))
    (old : Fast src x (fun j => edge (f j))) (new : Fast src x (fun j => edge (g j)))
    (cap : Bound src n) (s : Space src x)
    (hf : ∀ j, (f j).u < n j ∧ (f j).v < n j)
    (hg : ∀ j, (g j).u < n j ∧ (g j).v < n j) :
    Decides src x (fun j => Closure.admissible (Closure.shore (a j) (f j)) (cs j) (f j) (g j)) := by
  have cut := Decides.diff (h.onShore old new.fst s) (h.onShore old new.snd.fst s)
  have all := Decides.dall l s
    (fun j c => Growth.internal c.side (f j) → Growth.internal c.side (g j)) (by
      let ix (u : Slots cs) := u.1
      have arg := Fast.id (fun u : Slots cs => src u.1)
        (fun u => .pair (x u.1) (siteData (n u.1) (item cs u)))
      have test := arg.snd.internal (cap.pull ix) (arg.fst.comp (old.pull ix)) (fun u => hf u.1)
      exact test.imp (arg.snd.internal (cap.pull ix) (arg.fst.comp (new.pull ix)) (fun u => hg u.1)))
  exact (cut.and all).congr (by intro j;exact admissible_iff.symm)

theorem Fast.unwanted (h : Fast src x (fun j => tree (a j)))
    (r : Fast src x (fun j => tree (b j))) (s : Space src x) :
    Fast src x (fun j => optional edge ((a j).edges.find? (Closure.unwanted (b j)))) := by
  let es j := (a j).edges
  let ix (u : Slots es) := u.1
  have arg := Fast.id (fun u : Slots es => src u.1) (fun u => .pair (x u.1) (edge (item es u)))
  have hit := Decides.memEdge arg.snd (arg.fst.comp (r.snd.pull ix)) (h.snd.slots s)
  exact h.snd.find (h.snd.len s) (fun j => Closure.unwanted (b j))
    (hit.neg.congr (by simp [Closure.unwanted,es,ix]))

end KMST.RAM
