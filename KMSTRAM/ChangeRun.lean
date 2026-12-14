import KMSTRAM.Layers

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {G H : ι → Graph} {M : Nat} {us vs : ι → List Nat} {v r : ι → Nat}
  {a : ι → Tree} {es : ι → List Edge} {q : ι → KMST.Test.Scale}
  {E : ι → PrizeFlow.Set} {c : ι → PrizeFlow.Connection} {l : ι → PrizeFlow.Labels}

variable {b d : ι → Test.Block} {bs cs : ι → Test.Chain} {rs : ι → List Test.Chain}
  {w : ι → Nat}

namespace ScaleRun
variable (h : ScaleRun src x G q M)
include h

theorem quote (start : Fast src x (fun j => .atom (v j))) (dst : Fast src x (fun j => .atom (w j))) :
    Fraction src x (fun j => Test.quote (q j) (G j) (v j) (w j)) :=
  ((Fraction.const _ _ 4).mul h.threshold).add (h.fare (h.bestRoute start dst)
    (fun _ => (Test.best_spec _ _ _ _).1.valid) start dst)

theorem link (start : Fast src x (fun j => .atom (v j))) (dst : Fast src x (fun j => .atom (w j))) :
    Fast src x (fun j => edge (Test.link (q j) (G j) (v j) (w j))) := by
  have price := h.quote start dst
  have zero := Fraction.const src x 0
  exact start.pair (dst.pair ((Decides.priceLE zero price).select fraction price.run zero.run))

theorem changed : Fast src x (fun j => graph (Test.change (q j) (G j))) := by
  let vs j := List.range (G j).n
  let ws (m : Slots vs) := vs m.1
  have a := h.each h.vertices
  have arg := Fast.id (fun m : Slots ws => src m.1.1)
    (fun m => .pair (.pair (x m.1.1) (.atom (item vs m.1))) (.atom (item ws m)))
  have links := a.vertices.map (a.vertices.len a.space) edge
    (fun m => Test.link (q m.1) (G m.1) (item vs m)) ((a.each a.vertices).link arg.fst.snd arg.snd)
  have ext := h.vertices.dflatMap h.space (fun _ => edge)
    (fun j v => (vs j).map (Test.link (q j) (G j) v)) links
  exact h.data.fst.pair (h.data.snd.dappend ext h.space)

end ScaleRun
end KMST.RAM
