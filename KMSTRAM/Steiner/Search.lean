import KMSTRAM.Steiner.Round

namespace KMST.RAM
open KMST.Steiner
set_option autoImplicit false
local instance tuneSteinerSearch : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x : ι → Data}
  {G : ι → Graph} {n k u v : ι → Nat} {X : ι → List Nat}
  {p q : ι → List Wire} {e a : ι → Wire} {r : ι → Request}
  {A B : ι → Net} {H : Nat}

/-- At most one new block per round. No bit bound for a running rational
state is needed, since all charges are recomputed from the current paths. -/
theorem GraphRun.walkRun (g : GraphRun src x G)
    (l : Fast src x (fun j => row Data.atom (X j))) (valid : ∀ j, X j ⊆ List.range (G j).n)
    (root : Fast src x (fun j => .atom (u j))) (mem : ∀ j, u j ∈ X j)
    (count : Counter src x n) :
    Fast src x (fun j => net (walk (G j) (X j) (u j) (n j))) := by
  let ix (m : Steps n) := m.1
  let a (m : Steps n) := walk (G m.1) (X m.1) (u m.1) m.2.val
  have start := g.repriceRun (g.starRun l root) (fun j => (star_ok (valid j) (mem j)).short)
  have ok (m : Steps n) := walk_ok (valid m.1) (mem m.1) m.2.val
  have cap : Bound (fun m : Steps n => src m.1) (fun m => m.2.val) :=
    (count.bound.pull ix).mono (fun m => Nat.le_of_lt m.2.isLt)
  have size : Bound (fun m : Steps n => src m.1) (fun m => (a m).length) :=
    (((l.len g.space).pull ix).add (cap.mul (.const _ (Steiner.width levels)))).mono
      (fun m => (ok m).2)
  have room := (g.space.pull ix).extend (Foot.requestNet size (fun m => (ok m).1.short))
  have arg := Fast.id (fun m : Steps n => src m.1) (fun m => .pair (x m.1) (net (a m)))
  have sub := g.change ix arg.fst room
  have move := sub.advanceRun (arg.fst.comp (l.pull ix)) (fun m => valid m.1) arg.snd
    (fun m => (ok m).1)
  exact count.run.iterate count.bound net (fun j => walk (G j) (X j) (u j)) start move

theorem GraphRun.choicesRun (g : GraphRun src x G)
    (l : Fast src x (fun j => row Data.atom (X j))) (valid : ∀ j, X j ⊆ List.range (G j).n)
    (root : Fast src x (fun j => .atom (u j))) (mem : ∀ j, u j ∈ X j) :
    Fast src x (fun j => row net (choices (G j) (X j) (u j))) := by
  have len : Counter src x (fun j => (X j).length) := ⟨l.length,l.len g.space⟩
  have count : Counter src x (fun j => Steiner.rounds (G j).n (X j).length) :=
    ((Counter.const _ _ 50000).mul (g.count.add (.const _ _ 1))).mul (len.add (.const _ _ 1))
  let ts j := List.range (Steiner.rounds (G j).n (X j).length)
  let ix (m : Slots ts) := m.1
  have arg := Fast.id (fun m : Slots ts => src m.1)
    (fun m => .pair (x m.1) (.atom (item ts m)))
  have list := count.run.range count.bound
  have sub := g.slots list
  refine list.map (list.len g.space) net (fun j => walk (G j) (X j) (u j)) ?_
  exact sub.walkRun (arg.fst.comp (l.pull ix)) (fun m => valid m.1)
    (arg.fst.comp (root.pull ix)) (fun m => mem m.1)
    ⟨arg.snd,(count.bound.pull ix).mono (fun m => Nat.le_of_lt (List.mem_range.mp (item_mem ts m)))⟩

theorem steinerFast : SteinerFast Steiner.solver := by
  intro ι src x i vs job terms valid root _
  have g := job.toProblem.graphRun
  have key := job.data.snd.fst
  have all := g.choicesRun terms valid key root
  have best := all.least g.space (fun j => rent (i j).G)
    ((g.slots all).rentRun (Fast.id _ _).snd).run
  have out := best.defaultVal (a := fun _ => []) (Fast.nil _ _ request)
  exact g.extractRun key out

end KMST.RAM
