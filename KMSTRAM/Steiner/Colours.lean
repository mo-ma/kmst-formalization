import KMSTRAM.Steiner.Wire

namespace KMST.RAM
open KMST.Steiner
set_option autoImplicit false
local instance tuneSteinerColours : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x : ι → Data}
  {G : ι → Graph} {n k u v : ι → Nat} {X : ι → List Nat}
  {p q : ι → List Wire} {e a : ι → Wire} {r : ι → Request}
  {A B : ι → Net} {H : Nat}

/-- Store one label per vertex. The machine never recursively evaluates the
label function at the same vertex through exponentially many branches. -/
theorem Fast.wireJoin {c : ι → Nat → Nat} (l : Fast src x (fun j => RAM.labels (n j) (c j)))
    (size : Counter src x n) (key : Fast src x (fun j => wire (e j)))
    (bounds : ∀ j, (e j).1 < n j ∧ (e j).2 < n j) :
    Fast src x (fun j => RAM.labels (n j)
      (fun v => if c j v = c j (e j).2 then c j (e j).1 else c j v)) := by
  let vs j := List.range (n j)
  let ix (m : Slots vs) := m.1
  have arg := Fast.id (fun m : Slots vs => src m.1)
    (fun m => .pair (x m.1) (.atom (item vs m)))
  have left := arg.fst.comp ((l.labelAt size.bound key.fst (fun j => (bounds j).1)).pull ix)
  have right := arg.fst.comp ((l.labelAt size.bound key.snd (fun j => (bounds j).2)).pull ix)
  have here := (arg.fst.comp (l.pull ix)).labelAt (size.bound.pull ix) arg.snd
    (fun m => List.mem_range.mp (item_mem vs m))
  exact (size.run.range size.bound).map (size.bound.mono (by simp)) Data.atom
    (fun j v => if c j v = c j (e j).2 then c j (e j).1 else c j v)
    ((Decides.eq here right).select Data.atom left here)

theorem GraphRun.colours (g : GraphRun src x G)
    (list : Fast src x (fun j => row wire (p j))) (valid : ∀ j, p j ⊆ wires (G j)) :
    Fast src x (fun j => RAM.labels (G j).n (Steiner.labels (p j))) := by
  let ix (m : Slots p) := m.1
  have arg := Fast.id (fun m : Slots p => src m.1)
    (fun m => .pair (x m.1) (.pair (row wire (item p m :: after p m))
      (RAM.labels (G m.1).n (Steiner.labels (after p m)))))
  refine list.suffix (list.len g.space) (fun j q => RAM.labels (G j).n (Steiner.labels q))
    (g.vertices.congr (by simp [RAM.labels,Steiner.labels])) ?_
  exact arg.snd.snd.wireJoin ⟨arg.fst.comp (g.count.run.pull ix),g.order.pull ix⟩
    arg.snd.fst.uncons.fst (fun m => mem_wires.mp (valid _ (item_mem p m)))

theorem GraphRun.tiedRun (g : GraphRun src x G)
    (list : Fast src x (fun j => row wire (p j))) (valid : ∀ j, p j ⊆ wires (G j))
    (key : Fast src x (fun j => wire (e j))) (link : ∀ j, e j ∈ wires (G j)) :
    Decides src x (fun j => Tied (p j) (e j)) := by
  have c := g.colours list valid
  exact (Decides.eq (c.labelAt g.order key.fst (fun j => (mem_wires.mp (link j)).1))
    (c.labelAt g.order key.snd (fun j => (mem_wires.mp (link j)).2))).congr
    (fun j => tied_iff.symm)

end KMST.RAM
