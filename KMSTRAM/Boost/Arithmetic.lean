import KMSTRAM.ParcelScan
import KMST.Boost.Benchmark

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

theorem Fraction.conditional {P : ι → Prop} [DecidablePred P] (test : Decides src x P)
    (l : Fraction src x t) (r : Fraction src x z) (s : Space src x) :
    Fraction src x (fun j => if P j then t j else z j) :=
  Fast.price ((test.branch l.run r.run).congr (by intro j;split <;> rfl)) s

theorem Fraction.low (l : Fraction src x t) (r : Fraction src x z) (s : Space src x) :
    Fraction src x (fun j => min (t j) (z j)) :=
  (Fraction.conditional (Decides.priceLE l r) l r s).congr (by intro j;rw [Rat.min_def])

theorem Fraction.high (l : Fraction src x t) (r : Fraction src x z) (s : Space src x) :
    Fraction src x (fun j => max (t j) (z j)) :=
  (Fraction.conditional (Decides.priceLE l r) r l s).congr (by intro j;rw [Rat.max_def])

theorem Fraction.boostCut (c : Fraction src x B) :
    Fraction src x (fun j => Boost.threshold (B j)) :=
  (Fraction.const src x Boost.a).mul ((Fraction.const _ _ (1+Boost.η)).mul c)

theorem Fraction.boostUnit (c : Fraction src x B) :
    Fraction src x (fun j => Boost.unitCost (B j)) :=
  (Fraction.const _ _ (1+Boost.η)).mul c

theorem Fraction.choice (left : Fraction src x q) (w : Fraction src x z)
    (prem : Fraction src x t) (s : Space src x) :
    Fraction src x (fun j => Boost.choice (q j) (z j) (t j)) := by
  let val := Fraction.const src x
  have G := (val Boost.g).sub (((val 11).mul w).div (val 10))
  have W := (val (2*Boost.d)).sub ((val 2).mul w)
  have K := (left.sub (val Boost.c)).add G
  have R := (val Boost.a).sub left
  have S := G.add (prem.mul R)
  have raw := ((((val Boost.A₀).mul left).sub (val (2*Boost.d))).sub
    (val Boost.e₀)).div (val (84765/100000))
  have N := (val 0).high raw s
  have first := ((K.mul W).mul R).div (((K.add G).mul R).add (K.mul N))
  have second := (K.mul (W.sub (N.div (val 5)))).div (K.add G)
  have root := first.high second s
  exact (Fraction.conditional (Decides.priceLE left (val (200/1000))) S (S.low root s) s).div R

end KMST.RAM
