import KMSTRAM.Boost.Travel

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

open Purchase
def failure (i : Input) (k : Nat) (B : Rat) (a : Tree) :=
  failedAt i (First.upper B) (Boost.attempt i (pieces i B a) B (First.upper B) k)

theorem failure_same (i : Input) (k : Nat) (B : Rat) (a : Tree) :
    (failure i k B a).G = i.G ∧ (failure i k B a).fixed = i.fixed := by
  unfold failure
  cases Boost.attempt i (pieces i B a) B (First.upper B) k <;> exact ⟨rfl,rfl⟩

theorem Problem.tryTree (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (cost : Fraction src x B)
    (data : Fast src x (fun j => tree (a j))) (ok : ∀ j, Builds (i j).G (a j).vertices (a j).edges) :
    Fast src x (fun j => optional tree (Boost.tryTree (i j) (k j) (B j) (a j)).getLeft?) ∧
    Problem src x (fun j => failure (i j) (k j) (B j) (a j)) := by
  have run := h.attempt valid quota cost cost.upper (h.pieces cost data ok)
    (fun j => pieces_ok (ok j) (B j))
  unfold resultData at run
  refine ⟨run.fst.congr ?_,run.snd,?_,h.space⟩
  · intro j
    unfold Boost.tryTree
    cases Boost.attempt (i j) (Purchase.pieces (i j) (B j) (a j)) (B j) (First.upper (B j)) (k j) <;> rfl
  · simpa only [(failure_same _ _ _ _).1] using h.order

theorem Problem.partialSearch (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (cost : Fraction src x B)
    (data : Fast src x (fun j => tree (a j))) (ok : ∀ j, Builds (i j).G (a j).vertices (a j).edges) (inc : Fraction src x v) :
    Fast src x (fun j => optional tree (Boost.partialSearch (i j) (k j) (B j) (v j) (a j))) := by
  have run := h.attempt valid quota cost (((Fraction.const _ _ 1).add inc).mul h.price)
    (h.pieces cost data ok) (fun j => pieces_ok (ok j) (B j))
  unfold resultData at run
  refine run.fst.congr ?_
  intro j
  unfold Boost.partialSearch
  cases Boost.attempt (i j) (Purchase.pieces (i j) (B j) (a j)) (B j) ((1+v j)*(i j).price) (k j) <;> rfl

end KMST.RAM
