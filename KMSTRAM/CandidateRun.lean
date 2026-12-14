import KMSTRAM.AllocateRun

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.RAM
open Growth PrizeFlow Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {s u₁ : ι → Cash} {d : ι → Rat} {us vs : ι → List Nat} {v : ι → Nat}
  {E : ι → PrizeFlow.Set} {a : ι → Budget} {b : ι → Band} {bs : ι → List Band}
  {r : ι → Row} {rs : ι → List (Support.Weight Row)} {f : ι → PrizeFlow.Frame}
  {o : ι → Offer} {es : ι → List Edge} {e : ι → Edge}
  {z : ι → Alarm} {pop : ι → Population} {st : ι → PrizeFlow.State Population}

variable {as : ι → List History.Stage} {vs₁ : ι → List History.View} {vw : ι → History.View}
  {ws : ι → List History.Window} {w : ι → History.Window} {bal : ι → Nat → Rat}
  {op : ι → History.Operation} {stg : ι → History.Stage}
variable {ys : ι → List Reassignment.Row} {ar : ι → Reassignment.Row} {m : ι → Nat}

structure WindowsRun (src : ι → List Nat) (x : ι → Data) (n : ι → Nat)
    (ws : ι → List History.Window) (us : ι → List Nat) (bal : ι → Nat → Rat) : Prop where
  room : Space src x
  order : Counter src x n
  windows : Fast src x (fun j => row pane (ws j))
  ids : Fast src x (fun j => row Data.atom (us j))
  funds : Fast src x (fun j => heights (n j) (bal j))
  valid : ∀ j, us j ⊆ List.range (n j)

namespace WindowsRun
variable (h : WindowsRun src x n ws us bal)
include h

theorem horizon :
    Fraction src x (fun j => History.horizon (ws j) (us j) (bal j) explicit.beta) := by
  let ix (m : Slots us) := m.1
  have arg := Fast.id (fun m : Slots us => src m.1) (fun m => .pair (x m.1) (.atom (item us m)))
  have cost := (arg.fst.comp (h.funds.pull ix)).heightAt (h.order.bound.pull ix) arg.snd
    (fun m => List.mem_range.mp (h.valid m.1 (item_mem us m)))
  have total := h.ids.total h.room bal cost
  exact ((h.windows.elapsed h.room).add total).add
    ((Fraction.const _ _ explicit.beta).mul (h.windows.decrease h.room))

theorem row (key : Fast src x (fun j => .atom (v j))) (ok : ∀ j, v j < n j) :
    Fast src x (fun j => demand (n j) (History.row (ws j) (bal j)
      (History.horizon (ws j) (us j) (bal j) explicit.beta) (v j))) := by
  have avail := (h.windows.windowOld h.room key).add
    ((h.funds.heightAt h.order.bound key ok).price h.room)
  have time := h.horizon.sub ((h.windows.before h.room key).elapsed h.room)
  let xs j := List.range (n j)
  let ix (m : Slots xs) := m.1
  have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (.atom (item xs m)))
  have list := h.order.run.range h.order.bound
  have val := (arg.fst.comp (h.windows.pull ix)).prior (list.slots h.room)
    (arg.fst.comp (key.pull ix)) arg.snd
  have spent := list.map (list.len h.room) fraction (fun j => History.prior (ws j) (v j)) val.run
  exact key.pair (avail.run.pair (time.run.pair spent))

theorem choices :
    Fast src x (fun j => RAM.row (weighted Data.atom) (Reassignment.choices
      (History.candidates (ws j) (us j) (bal j) explicit.beta))) := by
  let ys j := History.sort (ws j) (us j)
  let ix (m : Slots ys) := m.1
  let env (m : Slots ys) := Data.pair (x m.1) (.atom (item ys m))
  have arg := Fast.id (fun m : Slots ys => src m.1) env
  have list := h.windows.sortTime h.room h.ids
  have sub : WindowsRun (fun m : Slots ys => src m.1) env (fun m => n m.1)
      (fun m => ws m.1) (fun m => us m.1) (fun m => bal m.1) :=
    ⟨list.slots h.room,(h.order.pull ix).comp arg.fst,arg.fst.comp (h.windows.pull ix),
      arg.fst.comp (h.ids.pull ix),arg.fst.comp (h.funds.pull ix),fun m => h.valid m.1⟩
  have valid j (v : Nat) (hv : v ∈ ys j) : v < n j :=
    List.mem_range.mp (h.valid j ((History.sort_spec _ _).1.mem_iff.mp hv))
  have got := list.dmap (list.len h.room) (fun j => demand (n j))
    (fun j => History.row (ws j) (bal j) (History.horizon (ws j) (us j) (bal j) explicit.beta))
    (sub.row arg.snd (fun m => valid m.1 _ (item_mem ys m)))
  refine got.allocate h.room h.order ?_
  intro j a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  exact valid j v hv

end WindowsRun
end KMST.RAM
