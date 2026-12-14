import KMSTRAM.Steiner.Kruskal

namespace KMST.RAM
open KMST.Steiner
set_option autoImplicit false
local instance tuneSteinerRound : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x : ι → Data}
  {G : ι → Graph} {n k u v : ι → Nat} {X : ι → List Nat}
  {p q : ι → List Wire} {e a : ι → Wire} {r : ι → Request}
  {A B : ι → Net} {H : Nat}

theorem GraphRun.advanceRun (g : GraphRun src x G)
    (l : Fast src x (fun j => row Data.atom (X j))) (valid : ∀ j, X j ⊆ List.range (G j).n)
    (old : Fast src x (fun j => net (A j))) (ok : ∀ j, Sound (G j) (X j) (A j)) :
    Fast src x (fun j => net (Steiner.advance (G j) (X j) (A j))) := by
  have candidates := g.blockRun l valid levels
  let bs j := blocks (G j) (X j) levels
  let ix (m : Slots bs) := m.1
  have arg := Fast.id (fun m : Slots bs => src m.1)
    (fun m => .pair (x m.1) (net (item bs m)))
  have sub := g.slots candidates
  have links (m : Slots bs) : Links (G m.1) (item bs m) :=
    Links.of_good (valid m.1) (fun r hr => ((blocks_iff.mp (item_mem bs m)).2 r hr).1)
  have trial := sub.updateRun (arg.fst.comp (old.pull ix))
    (fun m => Links.of_good (valid m.1) (ok m.1).good)
    (fun m => (ok m.1).short) arg.snd links
  have changed := candidates.map (candidates.len g.space) net (fun j => update (A j)) trial
  have all : Fast src x (fun j => row net (options (G j) (X j) (A j))) :=
    Fast.cons (a := A) old changed (changed.len g.space)
  have best := all.least g.space (fun j => phi (G j))
    ((g.slots all).phiRun (Fast.id _ _).snd).run
  have out : Fast src x (fun j => net (improve (G j) (X j) (A j))) := best.defaultVal old
  exact g.repriceRun out (fun j =>
    ((ok j).advance_ok.1.permute (reprice_perm _ _).symm).short)

theorem GraphRun.starRun (g : GraphRun src x G) (l : Fast src x (fun j => row Data.atom (X j)))
    (root : Fast src x (fun j => .atom (u j))) :
    Fast src x (fun j => net (star (u j) (X j))) := by
  let ix (m : Slots X) := m.1
  have arg := Fast.id (fun m : Slots X => src m.1)
    (fun m => .pair (x m.1) (.atom (item X m)))
  have link : Fast (fun m : Slots X => src m.1) (fun m => .pair (x m.1) (.atom (item X m)))
      (fun m => wire (u m.1,item X m)) := (arg.fst.comp (root.pull ix)).pair arg.snd
  exact l.map (l.len g.space) request (fun j v => ⟨(u j,v),[(u j,v)]⟩)
    (link.pair (link.cons (Fast.nil _ _ wire) (Bound.const _ 0)))

end KMST.RAM
