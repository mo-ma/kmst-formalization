import KMSTRAM.Steiner.Scan

namespace KMST.RAM
open KMST.Steiner
set_option autoImplicit false
local instance tuneSteinerKruskal : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x : ι → Data}
  {G : ι → Graph} {n k u v : ι → Nat} {X : ι → List Nat}
  {p q : ι → List Wire} {e a : ι → Wire} {r : ι → Request}
  {A B : ι → Net} {H : Nat}

def kruskalData (s : SweepState) := Data.pair (row wire s.1) (net s.2)

theorem GraphRun.keepRun (g : GraphRun src x G) (l : Fast src x (fun j => net (A j)))
    (links : ∀ j, Links (G j) (A j)) (short : ∀ j, Steiner.Bounded (A j))
    (base : Fast src x (fun j => row wire (p j))) (valid : ∀ j, p j ⊆ wires (G j)) :
    Fast src x (fun j => net (keep (p j) (A j))) := by
  let ix (m : Slots A) := m.1
  let state (m : Slots A) := ((A m.1).take m.2.val).foldl sweepStep (p m.1,[])
  let env (m : Slots A) := Data.pair (x m.1) (.pair (kruskalData (state m)) (request (item A m)))
  have spec (m : Slots A) := sweep_bounds (links m.1) (valid m.1) (short m.1) m.2.val
  have cap := (l.len g.space).pull ix
  have len : Bound (fun m : Slots A => src m.1) (fun m => (state m).1.length) :=
    (cap.add ((base.len g.space).pull ix)).mono (fun m => (spec m).2.1)
  have size : Bound (fun m : Slots A => src m.1) (fun m => (state m).2.length) :=
    cap.mono (fun m => (spec m).2.2.2)
  have st : Foot (fun m : Slots A => src m.1) (fun m => kruskalData (state m)) :=
    (Foot.wireList len).pair (Foot.requestNet size (fun m => (spec m).2.2.1))
  have head : Foot (fun m : Slots A => src m.1) (fun m => request (item A m)) :=
    ((Foot.atom _ _).pair (Foot.atom _ _)).pair
      (Foot.wireList ((Bound.const _ (depth levels)).mono (fun m => short _ _ (item_mem A m))))
  have space : Space (fun m : Slots A => src m.1) env :=
    (g.space.pull ix).extend (st.pair head)
  have arg := Fast.id (fun m : Slots A => src m.1) env
  have sub := g.change ix arg.fst space
  have test := sub.tiedRun arg.snd.fst.fst (fun m => (spec m).1) arg.snd.snd.fst
    (fun m => links _ _ (item_mem A m))
  have more := arg.snd.snd.fst.cons arg.snd.fst.fst len
  have kept := test.select net arg.snd.fst.snd (arg.snd.snd.cons arg.snd.fst.snd size)
  have run := l.fold (l.len g.space) kruskalData (fun _ => sweepStep) (fun j => (p j,[]))
    (base.pair (Fast.nil _ _ request)) (more.pair kept)
  have rev : Fast src x (fun j => net (keep (p j) (A j)).reverse) :=
    run.snd.congr (by intro j;rw [sweep_eq];simp)
  exact (rev.reverse (rev.len g.space)).congr (by simp [net])

theorem GraphRun.updateRun (g : GraphRun src x G)
    (l : Fast src x (fun j => net (A j))) (links : ∀ j, Links (G j) (A j))
    (short : ∀ j, Steiner.Bounded (A j))
    (block : Fast src x (fun j => net (B j))) (ok : ∀ j, Links (G j) (B j)) :
    Fast src x (fun j => net (update (A j) (B j))) := by
  have base := block.map (block.len g.space) wire (fun _ => Request.link)
    (by exact (Fast.id _ _).snd.fst)
  have run := g.keepRun l links short base (fun j => (ok j).map)
  exact block.append (block.len g.space) run (run.len g.space)

end KMST.RAM
