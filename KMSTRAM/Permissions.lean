import KMSTRAM.Common

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {a : ι → Tree} {v : ι → Nat} {cs : ι → List Site} {c : ι → Site}
  {z : ι → List Nat} {tr : ι → Trace}

open Closure

theorem Fast.subOn {d : ι → Site} (h : Fast src x (fun j => siteData (n j) (c j)))
    (g : Fast src x (fun j => siteData (n j) (d j))) (order : Counter src x n) (s : Space src x) :
    Decides src x (fun j => ∀ w ∈ List.range (n j), (c j).side w = true → (d j).side w = true) := by
  let vs j := List.range (n j)
  let ix (u : Slots vs) := u.1
  have arg := Fast.id (fun u : Slots vs => src u.1) (fun u => .pair (x u.1) (.atom (item vs u)))
  have valid (u : Slots vs) := List.mem_range.mp (item_mem vs u)
  have left := (arg.fst.comp (h.pull ix)).testSide (order.bound.pull ix) arg.snd valid
  have right := (arg.fst.comp (g.pull ix)).testSide (order.bound.pull ix) arg.snd valid
  exact Decides.dall (order.run.range order.bound) s
    (fun j w => (c j).side w = true → (d j).side w = true) (left.imp right)

theorem Problem.paidInside (r : Problem src x i) (key : Fast src x (fun j => .atom (v j)))
    (site : Fast src x (fun j => siteData (i j).G.n (c j))) :
    Decides src x (fun j => ∀ u ∈ Bridge.active (i j), u.owner = v j →
      ∀ w ∈ (i j).vertices, u.side w = true → (c j).side w = true) := by
  let l j := Bridge.active (i j)
  let ix (m : Slots l) := m.1
  have arg := Fast.id (fun m : Slots l => src m.1)
    (fun m => .pair (x m.1) (siteData (i m.1).G.n (item l m)))
  have same := Decides.eq arg.snd.fst (arg.fst.comp (key.pull ix))
  have inside := arg.snd.subOn (arg.fst.comp (site.pull ix)) ((r.orderRun.pull ix).comp arg.fst)
    (r.active.dslots r.space)
  exact Decides.dall r.active r.space (fun j u => u.owner = v j →
    ∀ w ∈ (i j).vertices, u.side w = true → (c j).side w = true) (same.imp inside)

theorem Problem.funded (r : Problem src x i) (site : Fast src x (fun j => siteData (i j).G.n (c j))) :
    Decides src x (fun j => Bridge.Funded (i j) (c j)) := by
  let vs j := (i j).vertices
  let ix (m : Slots vs) := m.1
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have sub := (r.pull ix).comp arg.fst (r.vertices.slots r.space)
  have d := arg.fst.comp (site.pull ix)
  have onSide := d.testSide sub.order arg.snd (fun m => List.mem_range.mp (item_mem vs m))
  have optionalV := (Decides.mem arg.snd sub.fixed (sub.fixed.len sub.space)).neg
  have eq := Decides.priceEq (sub.ownerFunds arg.snd) sub.price
  exact Decides.dall r.vertices r.space
    (fun j u => (c j).side u = true → u ∉ (i j).fixed ∧
      mass (run (i j)).trace (owner (i j) u) = (i j).price ∧
      ∀ b ∈ Bridge.active (i j), b.owner = u →
        ∀ w ∈ (i j).vertices, b.side w = true → (c j).side w = true)
    (onSide.imp (optionalV.and (eq.and (sub.paidInside arg.snd d))))

theorem Problem.refined (r : Problem src x i) :
    Fast src x (fun j => row (siteData (i j).G.n) (Bridge.refined (i j))) := by
  let l j := Bridge.core (i j)
  let ix (m : Slots l) := m.1
  have arg := Fast.id (fun m : Slots l => src m.1)
    (fun m => .pair (x m.1) (siteData (i m.1).G.n (item l m)))
  have sub := (r.pull ix).comp arg.fst (r.core.dslots r.space)
  exact r.core.dfilter r.space (fun j u => decide (Bridge.Funded (i j) u))
    ((sub.funded arg.snd).congr (by simp [ix,l]))

theorem Fast.close (b : Fast src x (fun j => tree (a j)))
    (l : Fast src x (fun j => row (siteData (n j)) (cs j)))
    (list : Fast src x (fun j => row Data.atom (z j))) (cap : Bound src n)
    (s : Space src x) (inside : ∀ j, Inside (n j) (a j))
    (valid : ∀ j, ∀ v ∈ z j, v < n j) :
    Fast src x (fun j => tree (Closure.close (a j) (cs j) (z j))) :=
  b.peelFor l list cap ⟨b.fst.length,b.fst.len s⟩ s inside valid

end KMST.RAM
