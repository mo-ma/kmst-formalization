import KMSTRAM.Boost.Memory

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false
local instance tuneSurvivors : Tuning := numerical

variable {ι κ α : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {t : ι → Rat} {h : ι → Growth.State} {f : ι → Funding}
  {v n : ι → Nat} {xs : ι → List α} {e : α → Data} {a : ι → Resource}
  {b : ι → Alarm} {vs : ι → List Nat}

open Boost.Predicted

theorem Problem.bare (r : Problem src x i) : Problem src x (fun j => Boost.Predicted.bare (i j)) :=
  ⟨r.data.fst.pair (r.data.snd.fst.pair ((Fast.nil _ _ Data.atom).pair r.price.run)),r.order,r.space⟩

theorem Problem.balances (r : Problem src x i) (pred : Fast src x (fun j => row Data.atom (vs j))) :
    Fast src x (fun j => row fraction (prices (Boost.Predicted.budget (i j) (vs j)) (Boost.Predicted.bare (i j)))) := by
  let l j := (i j).vertices
  let ix (m : Slots l) := m.1
  have arg := Fast.id (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (.atom (item l m)))
  refine r.vertices.map (r.vertices.len r.space) fraction
    (fun j => Boost.Predicted.payment (i j) (vs j)) ?_
  have sub := (r.pull ix).comp arg.fst (r.vertices.slots r.space)
  have got := Decides.mem arg.snd (arg.fst.comp (pred.pull ix)) ((pred.len r.space).pull ix)
  have fix := Decides.mem arg.snd sub.fixed (sub.fixed.len sub.space)
  have test : Decides (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (.atom (item l m)))
      (fun m => item l m ∈ Boost.outside (i m.1) (vs m.1)) :=
    (got.and fix.neg).congr (by simp [Boost.outside,ix])
  have paid := sub.spent (arg.fst.comp (r.trace.pull ix)) arg.snd
  exact ((Fraction.const _ _ (3/2)).mul
    (Fraction.conditional test paid (.const _ _ 0) sub.space)).run

theorem Problem.dormant (r : Problem src x i)
    (endState : Fast src x (fun j => ledger (i j).G.n (run (funding := f j) (i j)))) :
    Fast src x (fun j => row (siteData (i j).G.n) (Growth.inactive (funding := f j) (i j))) := by
  let ls j := (run (funding := f j) (i j)).phases
  let ix (m : Slots ls) := m.1
  have list := endState.snd.snd.snd
  have arg := Fast.id (fun m : Slots ls => src m.1)
    (fun m => .pair (x m.1) (phase (i m.1).G.n (item ls m)))
  have sub := (r.pull ix).comp arg.fst (list.dslots r.space)
  have ok (j : ι) := prefix_safe (f := f j) (i j) (Nat.le_refl _)
  exact list.dflatMap r.space (fun j => siteData (i j).G.n) (fun j a => a.inactive (i j))
    (sub.groups arg.snd (fun m _ hv => List.mem_range.mp
      ((letI := f m.1; (ok m.1).leaders _ (item_mem ls m)).1 hv)))

theorem Problem.listLive (r : Problem src x i)
    (endState : Fast src x (fun j => ledger (i j).G.n (run (funding := f j) (i j)))) :
    Fast src x (fun j => row Data.atom (liveSet (f := f j) (i j))) := by
  let l j := (i j).vertices
  let ix (m : Slots l) := m.1
  let cs (m : Slots l) := Growth.inactive (funding := f m.1) (i m.1)
  have arg := Fast.id (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (.atom (item l m)))
  have list := arg.fst.comp ((r.dormant (f := f) endState).pull ix)
  have room := r.vertices.slots r.space
  have test := Decides.dany list room (fun m c => c.side (item l m)) (by
    let jx (u : Slots cs) := u.1
    have env := Fast.id (fun u : Slots cs => src u.1.1)
      (fun u => .pair (.pair (x u.1.1) (.atom (item l u.1))) (siteData (i u.1.1).G.n (item cs u)))
    exact env.snd.testSide ((r.order.pull ix).pull jx) env.fst.snd
      (fun u => List.mem_range.mp (item_mem l u.1)))
  exact r.vertices.filter (r.vertices.len r.space)
    (fun j v => !(Growth.inactive (funding := f j) (i j)).any (fun c => c.side v))
    (test.neg.congr (by simp [ix,l]))

theorem Problem.firstTree (r : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (endState : Fast src x (fun j => ledger (i j).G.n (run (funding := f j) (i j)))) :
    Fast src x (fun j => tree (Boost.Predicted.first (f := f j) (i j))) := by
  have raw : Fast src x (fun j => tree (Growth.raw (funding := f j) (i j))) :=
    r.vertices.pair endState.snd.snd.fst
  have tr := raw.peel (r.dormant (f := f) endState) r.fixed r.orderRun r.space
    (fun j => ⟨fun _ h => List.mem_range.mp h,
      fun e he => letI := f j; (i j).G.endpoints e (((run_spec (funding := f j) (i j)).1.tight e he).1)⟩)
    (fun j _ hv => List.mem_range.mp (valid j hv))
  exact tr.snd.connect r.space r.data.snd.fst

end KMST.RAM
