import KMSTRAM.Boost.Steiner
import KMST.Steiner.Solver

namespace KMST.RAM
open KMST.Steiner
set_option autoImplicit false
local instance tuneSteinerWire : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x : ι → Data}
  {G : ι → Graph} {n k u v : ι → Nat} {X : ι → List Nat}
  {p q : ι → List Wire} {e a : ι → Wire} {r : ι → Request}
  {A B : ι → Net} {H : Nat}

def wire (e : Wire) := Data.pair (.atom e.1) (.atom e.2)
def request (r : Request) := Data.pair (wire r.link) (row wire r.path)
def net := row request

theorem Fast.allPairs (l : Fast src x (fun j => row Data.atom (X j))) (s : Space src x) :
    Fast src x (fun j => row wire (pairs (X j))) := by
  let ix (m : Slots X) := m.1
  let ys (m : Slots X) := X m.1
  have arg := Fast.id (fun m : Slots X => src m.1)
    (fun m => .pair (x m.1) (.atom (item X m)))
  have inner := Fast.id (fun w : Slots ys => src w.1.1)
    (fun w => .pair (.pair (x w.1.1) (.atom (item X w.1))) (.atom (item ys w)))
  refine l.dflatMap s (fun _ => wire) (fun j a => (X j).map (fun b => (a,b))) ?_
  exact (arg.fst.comp (l.pull ix)).map ((l.len s).pull ix) wire
    (fun m b => (item X m,b)) (inner.fst.snd.pair inner.snd)

theorem GraphRun.wiresRun (g : GraphRun src x G) :
    Fast src x (fun j => row wire (wires (G j))) := g.vertices.allPairs g.space

theorem Decides.wireMem (key : Fast src x (fun j => wire (e j)))
    (list : Fast src x (fun j => row wire (p j))) (s : Space src x) :
    Decides src x (fun j => e j ∈ p j) := by
  let ix (m : Slots p) := m.1
  have arg := Fast.id (fun m : Slots p => src m.1)
    (fun m => .pair (x m.1) (wire (item p m)))
  have w := arg.fst.comp (key.pull ix)
  have eq := (Decides.eq arg.snd.fst w.fst).and (Decides.eq arg.snd.snd w.snd)
  exact (Decides.dany list s (fun j a => a = e j)
    (eq.congr (by intro m;exact Prod.ext_iff.symm))).congr (by simp)

theorem Fast.loadRun (l : Fast src x (fun j => net (A j))) (s : Space src x)
    (key : Fast src x (fun j => wire (e j))) :
    Counter src x (fun j => load (A j) (e j)) := by
  let ix (m : Slots A) := m.1
  have arg := Fast.id (fun m : Slots A => src m.1)
    (fun m => .pair (x m.1) (request (item A m)))
  have mem := Decides.wireMem (arg.fst.comp (key.pull ix)) arg.snd.snd (l.slots s)
  have list := l.dfilter s (fun j r => decide (e j ∈ r.path)) (mem.congr (by simp [ix]))
  exact ⟨list.length.congr (by intro j;rw [load,List.countP_eq_length_filter]),
    (l.len s).mono (fun _ => List.countP_le_length)⟩

theorem Counter.shareRun (h : Counter src x n) :
    Fraction src x (fun j => share (n j)) :=
  (Fraction.const _ _ 1).div (h.run.cast h.bound)

theorem harm_sum (n : Nat) : total (fun k => share (k+1)) (List.range n) = harm n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,total_append,ih,total,total,Rat.add_zero,harm]

theorem Counter.harmRun (h : Counter src x n) (s : Space src x) :
    Fraction src x (fun j => harm (n j)) := by
  let l j := List.range (n j)
  have arg := Fast.id (fun m : Slots l => src m.1)
    (fun m => .pair (x m.1) (.atom (item l m)))
  have a : Counter (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (.atom (item l m)))
      (item l) := ⟨arg.snd,(h.bound.pull (fun m : Slots l => m.1)).mono
        (fun m => Nat.le_of_lt (List.mem_range.mp (item_mem l m)))⟩
  exact ((h.run.range h.bound).total s (fun _ k => share (k+1))
    (a.add (.const _ _ 1)).shareRun.run).congr (fun j => harm_sum _)

end KMST.RAM
