import KMSTRAM.Boost.Query

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

variable {repair : Boost.Repair}
open Boost (Endpoint quote ask predict reserve weight top)

theorem combine_eq (repair : Boost.Repair) (i : Input) (B : Rat) (k : Nat) (l r : Endpoint Tree) :
    Boost.combine (Boost.predict repair) i B k l r =
      let v := Boost.increment (Boost.reserve i B) l
      let j := Boost.raised i v
      let swap := Boost.finalExchange j k B l r
      (Boost.partialSearch i k B v l.offer.data).getD
        (if 0 < Boost.excess j k B then
          (Boost.helpers i k B (Boost.predict repair i j B l.offer.data)).getD swap
         else swap) := by
  unfold Boost.combine
  dsimp only
  cases Boost.partialSearch i k B (Boost.increment (Boost.reserve i B) l) l.offer.data <;> rfl

theorem PremiumJob.combine (h : PremiumJob src x i) (solver : Predictor repair)
    (quota : Counter src x k) (cost : Fraction src x B) (l r : Rat) :
    Fast src x (fun j => tree (Boost.combine (Boost.predict repair) (i j) (B j) (k j)
      (endpoint (i j) (B j) l) (endpoint (i j) (B j) r))) := by
  obtain ⟨p,ok⟩ := h.prize l
  obtain ⟨q,good⟩ := h.prize r
  let v j := Boost.increment (Boost.reserve (i j) (B j)) (endpoint (i j) (B j) l)
  have inc : Fraction src x v :=
    (h.credit cost p).choice (h.reserve cost).weight (.const _ _ l) h.space
  have raised : Problem src x (fun j => Boost.raised (i j) (v j)) :=
    h.point (h.boostLine (((Fraction.const _ _ 1).add inc).mul h.price)) (.const _ _ 1)
  have first := h.partialSearch h.valid quota cost p ok inc
  have retry := h.predict solver quota cost p ok raised (fun _ => rfl) (fun _ => rfl)
  have pair := raised.settleRun h.valid quota cost
    (raised.pieces cost p ok) (fun j => pieces_ok (a := Boost.raised (i j) (v j)) (ok j) (B j))
    (raised.pieces cost q good) (fun j => pieces_ok (a := Boost.raised (i j) (v j)) (good j) (B j))
  have pos := Decides.price (.const _ _ 0) (raised.excess quota cost)
  have next := pos.select tree (retry.defaultVal pair) pair
  refine (first.defaultVal next).congr ?_
  intro j
  rw [combine_eq]
  rfl

end KMST.RAM
