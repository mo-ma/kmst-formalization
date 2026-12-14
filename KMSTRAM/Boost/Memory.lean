import KMSTRAM.Boost.Advance
import KMSTRAM.LoopSize

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false
local instance tuneMemory : Tuning := numerical

variable {ι κ α : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {t : ι → Rat} {h : ι → Growth.State} {f : ι → Funding}
  {v n : ι → Nat} {xs : ι → List α} {e : α → Data} {a : ι → Resource}
  {b : ι → Alarm} {vs : ι → List Nat}

open Boost.Predicted

theorem Problem.growthBound (r : Problem src x i)
    (cash : Fast src x (fun j => row fraction (prices (f j) (i j)))) :
    Bound src (fun j => growthBits (f := f j) (i j) (2*(i j).G.n)) := by
  have z := r.data.fst.snd
  have edgePrices := z.map (z.len r.space) fraction (fun _ => Edge.weight)
    (by exact (Fast.id _ _).snd.snd.snd)
  have len := ((edgePrices.dappend cash r.space).digits r.space).bound
  have full := (Bound.const _ 2).mul r.order
  exact len.add (((full.mul r.order).add (Bound.const _ 2)).mul full)

theorem Problem.growthFoot (r : Problem src x i)
    (cash : Fast src x (fun j => row fraction (prices (f j) (i j))))
    (small : ∀ j, n j ≤ 2*(i j).G.n)
    (safe : ∀ j, Safe (f := f j) (i j) (h j) (n j)) :
    Foot src (fun j => ledger (i j).G.n (h j)) := by
  let tr j := (h j).trace
  let ph j := (h j).phases
  let it (m : Slots tr) := m.1
  let ip (m : Slots ph) := m.1
  have cap := r.growthBound cash
  have full := (Bound.const _ 2).mul r.order
  have count := full.mono small
  have length : Bound src (fun j => (tr j).length) :=
    (full.mul r.order).mono (fun j => letI := f j; (safe j).history (small j))
  have trace : Foot src (fun j => row (payment (i j).G.n) (tr j)) :=
    Foot.dlist (e := fun j => payment (i j).G.n) length
      ((Foot.site (r.order.pull it) (fun m => (item tr m).1)).pair
        (Foot.price (f := fun m => (item tr m).2) (Precision.of_small (cap.pull it)
          (fun m => (letI := f m.1; (safe m.1).bits (small m.1)).1 _ (item_mem tr m)))))
  have ticks : Bound src (fun j => (ph j).length) := count.mono (fun j => letI := f j; (safe j).phases)
  have leaders : Bound (fun m : Slots ph => src m.1)
      (fun m => (item ph m).leaders.length) := by
    refine (r.order.pull ip).mono ?_
    intro m
    letI := f m.1
    obtain ⟨sub,nd⟩ := (safe m.1).leaders _ (item_mem ph m)
    exact Nat.le_trans (length_subset nd sub) (Nat.le_of_eq List.length_range)
  have phases : Foot src (fun j => row (phase (i j).G.n) (ph j)) :=
    Foot.dlist (e := fun j => phase (i j).G.n) ticks
      ((Foot.labels (r.order.pull ip) (fun m => (item ph m).label)).pair
        ((Foot.nats leaders).pair (Foot.price (f := fun m => (item ph m).duration)
          (Precision.of_small (cap.pull ip)
            (fun m => (letI := f m.1; (safe m.1).bits (small m.1)).2 _ (item_mem ph m))))))
  have recs := Foot.recorded (es := fun j => (h j).recorded) r.graphRun.size
    (count.mono (fun j => letI := f j; (safe j).edges)) (fun j e he => (letI := f j; (safe j).ok.tight e he).1)
  exact (Foot.labels r.order (fun j => (h j).color)).pair (trace.pair (recs.pair phases))

theorem Problem.grow (r : Problem src x i)
    (cash : Fast src x (fun j => row fraction (prices (f j) (i j)))) :
    Fast src x (fun j => ledger (i j).G.n (run (funding := f j) (i j))) := by
  let count j := 2*(i j).G.n
  let state j := Boost.Predicted.prefixRun (f := f j) (i j)
  have ticks : Counter src x count := (Counter.const _ _ 2).mul r.orderRun
  have init : Fast src x (fun j => ledger (i j).G.n initial) := by
    have list := r.vertices.congr (z := fun j => labels (i j).G.n id)
      (by intro j;simp [labels,Input.vertices])
    exact list.pair (Fast.fixed _ _ (.pair (.pair (.atom 0) (.atom 0))
      (.pair (.pair (.atom 0) (.atom 0)) (.pair (.atom 0) (.atom 0)))))
  refine ticks.run.diterate ticks.bound (fun j => ledger (i j).G.n) state init ?_
  let ix (m : Steps count) := m.1
  let n (m : Steps count) := m.2.val
  have small (m : Steps count) : n m ≤ count m.1 := Nat.le_of_lt m.2.isLt
  have room := (r.space.pull ix).extend
    ((r.pull ix).growthFoot (f := fun m => f m.1) (h := fun m => state m.1 (n m)) (cash.pull ix) small
      (fun m => prefix_safe (f := f m.1) (i m.1) (small m)))
  have stage : Clock (fun m : Steps count => src m.1)
      (fun m => .pair (x m.1) (ledger (i m.1).G.n (state m.1 (n m))))
      (fun m => i m.1) (fun m => f m.1) (fun m => state m.1 (n m)) :=
    ⟨(r.pull ix).comp (Fast.id _ _).fst room,(Fast.id _ _).fst.comp (cash.pull ix),
      (Fast.id _ _).snd⟩
  exact stage.advance.congr (by intro m;letI := f m.1;unfold state n;rw [Boost.Predicted.prefix_step])

end KMST.RAM
