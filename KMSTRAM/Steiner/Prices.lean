import KMSTRAM.Steiner.Wire

namespace KMST.RAM
open KMST.Steiner
set_option autoImplicit false
local instance tuneSteinerPrices : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x : ι → Data}
  {G : ι → Graph} {n k u v : ι → Nat} {X : ι → List Nat}
  {p q : ι → List Wire} {e a : ι → Wire} {r : ι → Request}
  {A B : ι → Net} {H : Nat}

theorem GraphRun.distanceRun (g : GraphRun src x G) (key : Fast src x (fun j => wire (e j))) :
    Fraction src x (fun j => lengthOf (G j) (e j)) :=
  g.data.distance g.size key.fst key.snd

theorem GraphRun.phiRun (g : GraphRun src x G) (l : Fast src x (fun j => net (A j))) :
    Fraction src x (fun j => phi (G j) (A j)) := by
  let ws j := wires (G j)
  let ix (m : Slots ws) := m.1
  have arg := Fast.id (fun m : Slots ws => src m.1)
    (fun m => .pair (x m.1) (wire (item ws m)))
  have sub := g.slots g.wiresRun
  have count := (arg.fst.comp (l.pull ix)).loadRun sub.space arg.snd
  exact g.wiresRun.total g.space (fun j e => harm (load (A j) e) * lengthOf (G j) e)
    ((count.harmRun sub.space).mul (sub.distanceRun arg.snd)).run

theorem GraphRun.tollRun (g : GraphRun src x G) (l : Fast src x (fun j => net (A j)))
    (key : Fast src x (fun j => request (r j))) :
    Fraction src x (fun j => toll (G j) (A j) (r j)) := by
  let ws j := wires (G j)
  let ix (m : Slots ws) := m.1
  have arg := Fast.id (fun m : Slots ws => src m.1)
    (fun m => .pair (x m.1) (wire (item ws m)))
  have sub := g.slots g.wiresRun
  have count := (arg.fst.comp (l.pull ix)).loadRun sub.space arg.snd
  have mem := Decides.wireMem arg.snd (arg.fst.comp (key.snd.pull ix)) sub.space
  have bill := count.shareRun.mul (sub.distanceRun arg.snd)
  exact g.wiresRun.total g.space
    (fun j e => if e ∈ (r j).path then share (load (A j) e) * lengthOf (G j) e else 0)
    (Fraction.conditional mem bill (.const _ _ 0) sub.space).run

theorem GraphRun.usedRun (g : GraphRun src x G) (l : Fast src x (fun j => net (A j))) :
    Fast src x (fun j => row wire (used (G j) (A j))) := by
  let ws j := wires (G j)
  let ix (m : Slots ws) := m.1
  have arg := Fast.id (fun m : Slots ws => src m.1)
    (fun m => .pair (x m.1) (wire (item ws m)))
  have sub := g.slots g.wiresRun
  have count := (arg.fst.comp (l.pull ix)).loadRun sub.space arg.snd
  exact g.wiresRun.dfilter g.space (fun j e => decide (0 < load (A j) e))
    ((Decides.le count.run (Fast.const _ _ 0)).neg.congr (by simp [ix,ws,Nat.pos_iff_ne_zero]))

theorem GraphRun.rentRun (g : GraphRun src x G) (l : Fast src x (fun j => net (A j))) :
    Fraction src x (fun j => rent (G j) (A j)) := by
  have ws := g.usedRun l
  let us j := used (G j) (A j)
  have arg := Fast.id (fun m : Slots us => src m.1)
    (fun m => .pair (x m.1) (wire (item us m)))
  have run := ws.total g.space (fun j => lengthOf (G j))
    ((g.slots ws).distanceRun arg.snd).run
  exact run.congr (by intro j;simp only [used,total_filter,decide_eq_true_eq,rent])

theorem GraphRun.extractRun (g : GraphRun src x G) (root : Fast src x (fun j => .atom (u j)))
    (l : Fast src x (fun j => net (A j))) :
    Fast src x (fun j => tree (Steiner.extract (G j) (u j) (A j))) := by
  have ws := g.usedRun l
  let us j := used (G j) (A j)
  have arg := Fast.id (fun m : Slots us => src m.1)
    (fun m => .pair (x m.1) (wire (item us m)))
  have sub := g.slots ws
  have routes := ws.dflatMap g.space (fun _ => edge)
    (fun j e => Metric.path (G j) e.1 e.2) (sub.data.path sub.size arg.snd.fst arg.snd.snd)
  exact routes.connect g.space root

end KMST.RAM
