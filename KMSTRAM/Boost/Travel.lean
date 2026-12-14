import KMSTRAM.Boost.Direct

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

open Purchase
open Boost.Sweep (Result atTime)

def answerOf : Result → Option Tree
  | .answer t => some t
  | _ => none

def failedAt (i : Input) (U : Rat) : Result → Input
  | .violation z => atTime i U z
  | _ => i

def resultData (i : Input) (U : Rat) (r : Result) :=
  Data.pair (optional tree (answerOf r)) (problem (failedAt i U r))

theorem Problem.travel (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (cost : Fraction src x B) (upper : Fraction src x U)
    (list : Fast src x (fun j => row parcel (ps j))) (ok : ∀ j, Checked (i j) (ps j)) :
    Fast src x (fun j => resultData (i j) (U j)
      (Boost.Sweep.travel (i j) (ps j) (B j) (U j) (k j))) := by
  have g := h.enabled list
  have br := h.boostBracket g valid valid cost upper quota
  have z := h.boostBoundary g cost upper quota br
  have pt := h.point (h.boostLine upper) z
  have guard := (Decides.priceLE cost.boostCut (pt.value quota)).and
    (Decides.price (pt.gain valid list ok) (pt.excess quota cost))
  have ans := h.boostAnswer valid quota upper cost list ok
  have none := Fast.fixed src x (optional tree none)
  have test := h.askBoost g valid valid cost upper quota (.const _ _ 1)
  refine (test.branch (guard.branch (none.pair pt.data)
    (ans.some.pair h.data)) (none.pair h.data)).congr ?_
  intro j
  simp only [Boost.Sweep.ask,decide_eq_true_eq,Boost.Sweep.travel,atTime]
  split
  · split <;> rfl
  · rfl

theorem Problem.attempt (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (cost : Fraction src x B) (upper : Fraction src x U)
    (list : Fast src x (fun j => row parcel (ps j))) (ok : ∀ j, Checked (i j) (ps j)) :
    Fast src x (fun j => resultData (i j) (U j)
      (Boost.attempt (i j) (ps j) (B j) (U j) (k j))) := by
  have guard := Decides.price (h.gain valid list ok) (h.excess quota cost)
  have test := Decides.le quota.run ((h.enabled list).size valid).run
  have pt := h.point (h.boostLine upper) (.const _ _ 0)
  have fail := (Fast.fixed src x (optional tree none)).pair pt.data
  have ans := (h.singleRun valid quota list ok).some.pair h.data
  refine (guard.branch fail (test.branch ans (h.travel valid quota cost upper list ok))).congr ?_
  intro j
  dsimp only [Boost.attempt]
  split
  · rfl
  · split <;> rfl

end KMST.RAM
