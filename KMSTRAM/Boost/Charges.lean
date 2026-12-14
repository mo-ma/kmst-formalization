import KMSTRAM.Boost.Sweep

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

open Purchase

def Checked (i : Input) (ps : List Parcel) := ∀ p ∈ ps, ParcelOK i.G.n p

theorem Fast.fee (key : Fast src x (fun j => parcel (c j))) (s : Space src x) :
    Fraction src x (fun j => Boost.fee (c j)) :=
  ((key.fst.partCost s).add (key.snd.fst.snd.snd.price s)).div (.const _ _ 2)

theorem Fast.fees (list : Fast src x (fun j => row parcel (ps j))) (s : Space src x) :
    Fraction src x (fun j => KMST.total Boost.fee (ps j)) := by
  refine list.dtotal s (fun _ => Boost.fee) ?_
  exact ((Fast.id _ _).snd.fee (list.slots s)).run

theorem Problem.discountTest {d : ι → Site} (h : Problem src x i)
    (valid : ∀ j, (i j).fixed ⊆ (i j).vertices) (nodes : Fast src x (fun j => row Data.atom (vs j)))
    (ok : ∀ j, ∀ w ∈ vs j, w < (i j).G.n)
    (site : Fast src x (fun j => siteData (i j).G.n (d j))) :
    Decides src x (fun j => Growth.discount (i j) (vs j) (d j)) := by
  have fixed := site.clearOf h.order h.fixed (h.fixed.len h.space)
    (fun j _ hv => List.mem_range.mp (valid j hv))
  have seen := site.clearOf h.order nodes (nodes.len h.space) ok
  exact (fixed.and seen.neg).congr (by simp [Growth.discount,mandatory])

theorem Problem.mark {d : ι → Site} (h : Problem src x i)
    (valid : ∀ j, (i j).fixed ⊆ (i j).vertices) (list : Fast src x (fun j => row parcel (ps j)))
    (ok : ∀ j, Checked (i j) (ps j)) (site : Fast src x (fun j => siteData (i j).G.n (d j))) :
    Decides src x (fun j => Boost.mark (i j) (ps j) (d j)) := by
  have nodes := list.dflatMap h.space (fun _ => Data.atom) (fun _ => Parcel.nodes)
    (by exact (Fast.id _ _).snd.fst.snd.fst)
  refine h.discountTest valid nodes ?_ site
  intro j w hw
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hw
  exact (ok j p hp).1 w mem

theorem Problem.gain (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (list : Fast src x (fun j => row parcel (ps j))) (ok : ∀ j, Checked (i j) (ps j)) :
    Fraction src x (fun j => Boost.gain (i j) (ps j)) := by
  let tr j := (run (i j)).trace
  let ix (m : Slots tr) := m.1
  have arg := Fast.id (fun m : Slots tr => src m.1)
    (fun m => .pair (x m.1) (payment (i m.1).G.n (item tr m)))
  have sub := (h.pull ix).comp arg.fst (h.trace.dslots h.space)
  have test := sub.mark (fun m => valid m.1) (arg.fst.comp (list.pull ix)) (fun m => ok m.1) arg.snd.fst
  exact (h.trace.traceMass h.space (fun j => Boost.mark (i j) (ps j)) test).sub
    (list.fees h.space)

theorem Problem.net (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (list : Fast src x (fun j => row parcel (ps j))) (ok : ∀ j, Checked (i j) (ps j))
    (key : Fast src x (fun j => parcel (c j))) (good : ∀ j, ParcelOK (i j).G.n (c j)) :
    Fraction src x (fun j => Boost.net (i j) (ps j) (c j)) := by
  let tr j := (run (i j)).trace
  let ix (m : Slots tr) := m.1
  have arg := Fast.id (fun m : Slots tr => src m.1)
    (fun m => .pair (x m.1) (payment (i m.1).G.n (item tr m)))
  have sub := (h.pull ix).comp arg.fst (h.trace.dslots h.space)
  have test := sub.mark (fun m => valid m.1) (arg.fst.comp (list.pull ix)) (fun m => ok m.1) arg.snd.fst
  have kept := h.trace.dfilter h.space (fun j a => !(Boost.mark (i j) (ps j) a.1))
    (test.neg.congr (by simp [ix,tr]))
  let rem j := Boost.residual (i j) (ps j) (tr j)
  let iy (m : Slots rem) := m.1
  have w := Fast.id (fun m : Slots rem => src m.1)
    (fun m => .pair (x m.1) (payment (i m.1).G.n (item rem m)))
  have rest := (h.pull iy).comp w.fst (kept.dslots h.space)
  have hit := rest.parcelTest (fun m => valid m.1) (w.fst.comp (key.pull iy))
    (fun m => good m.1) w.snd.fst
  exact (kept.traceMass h.space (fun j => (c j).test (i j)) hit).sub (key.fee h.space)

end KMST.RAM
