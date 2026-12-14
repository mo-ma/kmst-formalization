import KMSTRAM.Boost.Exchange
import KMSTRAM.Boost.Sweep

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

open Purchase

theorem Problem.boostDirect (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (list : Fast src x (fun j => row parcel (ps j)))
    (upper : Fraction src x U) (price : Fraction src x z) (choose : Decides src x (fun j => b j))
    (lo : Fraction src x t) (hi : Fraction src x q) :
    Fast src x (fun j => tree (Boost.Sweep.answer (i j) (k j) (U j) (ps j) (z j)
      (.direct (b j) (t j) (q j)))) := by
  have p := h.boostLine upper
  have base := h.pick (h.enabled list) choose
  have link := (base.point p price).transition (base.point p lo) (base.point p hi)
    (fun _ => rfl) (fun _ => rfl) (fun j => picked_valid (c := Purchase.enabled (i j) (ps j)) (valid j) (valid j) _) quota
  have yes := (h.point p price).restore list link quota
  have no := link.orderTree h.data.snd.fst h.space
  exact (choose.select tree yes no).congr (by intro j;rfl)

theorem Problem.boostAnswer (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (upper : Fraction src x U)
    (value : Fraction src x B) (list : Fast src x (fun j => row parcel (ps j)))
    (ok : ∀ j, Checked (i j) (ps j)) :
    Fast src x (fun j =>
      let w := Purchase.enabled (i j) (ps j)
      let br := Boost.Sweep.bracket (i j) w (B j) (U j) (k j)
      let z := Boost.Sweep.boundary (i j) w (B j) (U j) (k j) br
      tree (Boost.Sweep.answer (i j) (k j) (U j) (ps j) z
        (Boost.Sweep.action (i j) w (B j) (U j) (k j) br z))) := by
  have bought := h.enabled list
  have br := h.boostBracket bought valid valid value upper quota
  have z := h.boostBoundary bought value upper quota br
  have lo := br.fst.price h.space
  have hi := br.snd.price h.space
  have l := h.useBoost value upper quota lo
  have r := h.useBoost value upper quota hi
  have p := h.boostLine upper
  have left := ((h.pick bought l).point p z).size (fun j => picked_valid (c := Purchase.enabled (i j) (ps j)) (valid j) (valid j) _)
  have right := ((h.pick bought r).point p z).size (fun j => picked_valid (c := Purchase.enabled (i j) (ps j)) (valid j) (valid j) _)
  have one := h.boostDirect valid quota list upper z l lo z
  have two := h.boostDirect valid quota list upper z r z hi
  have three := (h.point p z).singleRun valid quota list ok
  have test := Decides.le quota.run left.run
  have other := Decides.lt right.run quota.run
  refine (test.branch one (other.branch two three)).congr ?_
  intro j
  dsimp only [Boost.Sweep.action]
  split
  · rfl
  · split <;> rfl

end KMST.RAM
