import KMSTRAM.Boost.Segment

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

open Purchase

theorem Problem.excess (h : Problem src x i) (quota : Counter src x k) (b : Fraction src x B) :
    Fraction src x (fun j => Boost.excess (i j) (k j) (B j)) :=
  (h.value quota).sub b.boostCut

theorem Problem.exchangeRun (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (b : Fraction src x B)
    (base : Fast src x (fun j => row parcel (ps j))) (ok : ∀ j, Checked (i j) (ps j))
    (seq : Fast src x (fun j => row parcel (ds j))) (good : ∀ j, Checked (i j) (ds j)) :
    Fast src x (fun j => tree (Boost.exchange (i j) (k j) (B j) (ps j) (ds j))) := by
  let cut j := Boost.excess (i j) (k j) (B j)
  let pair j := Boost.parts (i j) (cut j) (ps j) (ds j)
  have pieces := h.splitParts valid (h.excess quota b) base ok seq good
  have left (j : ι) : Checked (i j) (pair j).1 :=
    (checked_split (p := ps j) (good j) (cut j)).1
  have right (j : ι) : Checked (i j) (pair j).2 :=
    (checked_split (p := ps j) (good j) (cut j)).2
  have add := h.netEach valid base ok pieces.fst left
  have undo := h.netEach valid pieces.fst left base ok
  have rest := h.netEach valid (Fast.nil _ _ parcel) (by intro j p hp;cases hp) pieces.snd right
  have first := h.segment valid quota base (pieces.fst.orderBy (w := fun j => Boost.net (i j) (ps j)) h.space add)
  have second := h.segment valid quota pieces.fst (base.orderBy (w := fun j => Boost.net (i j) (pair j).1) h.space undo)
  have last := h.segment valid quota pieces.fst (pieces.snd.orderBy (w := fun j => Boost.net (i j) []) h.space rest)
  have both := (h.enabled (base.dappend pieces.fst h.space)).size valid
  have alone := (h.enabled pieces.fst).size valid
  exact (Decides.le quota.run both.run).select tree first
    ((Decides.le quota.run alone.run).select tree second last)

theorem Problem.settleRun (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (b : Fraction src x B)
    (base : Fast src x (fun j => row parcel (ps j))) (ok : ∀ j, Checked (i j) (ps j))
    (seq : Fast src x (fun j => row parcel (ds j))) (good : ∀ j, Checked (i j) (ds j)) :
    Fast src x (fun j => tree (Boost.settle (i j) (k j) (B j) (ps j) (ds j))) :=
  (Decides.price (.const _ _ 0) (h.excess quota b)).select tree
    (h.exchangeRun valid quota b base ok seq good)
    ((Decides.le quota.run (h.size valid).run).select tree
      (h.singleRun valid quota base ok) (h.singleRun valid quota seq good))

end KMST.RAM
