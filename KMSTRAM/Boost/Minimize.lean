import KMSTRAM.Boost.Optimize

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

theorem Problem.improve {tr : ι → Trace} {p : ι → Site × Rat}
    (h : Problem src x i) (g' : Problem src x g) (valid : ∀ j, (g j).fixed ⊆ (g j).vertices)
    (history : Fast src x (fun j => row (payment (g j).G.n) (p j :: tr j)))
    (nodes : Fast src x (fun j => row Data.atom (vs j))) (ok : ∀ j, ∀ w ∈ vs j, w < (g j).G.n) :
    Fast src x (fun j => row Data.atom (Boost.update (i j) (g j) (Boost.relative (i j) (g j))
      (tr j) (p j).1 (p j).2 (vs j))) := by
  have inc := (g'.price.div h.price).sub (.const _ _ 1)
  have cut := nodes.sideFilter history.duncons.fst.fst g'.order h.space ok
  have value := h.profit g' valid inc history cut.1 (fun j w hw => ok j w (List.mem_filter.mp hw).1)
  exact (Decides.price value (.const _ _ 0)).select (row Data.atom) cut.2 nodes

theorem Problem.minimize (h : Problem src x i) (g' : Problem src x g)
    (valid : ∀ j, (g j).fixed ⊆ (g j).vertices)
    (nodes : Fast src x (fun j => row Data.atom (vs j))) (ok : ∀ j, ∀ w ∈ vs j, w < (g j).G.n) :
    Fast src x (fun j => row Data.atom (Boost.minimize (i j) (g j) (vs j))) := by
  let tr j := (run (g j)).trace
  let ix (m : Slots tr) := m.1
  let best j T := Boost.optimize (i j) (g j) (Boost.relative (i j) (g j)) (vs j) T
  let us (m : Slots tr) := best m.1 (after tr m)
  have len : Bound (fun m : Slots tr => src m.1) (fun m => (us m).length) :=
    ((nodes.len h.space).pull ix).mono (fun m => (optimize_sub _ _ _ _ _).length_le)
  refine g'.trace.dsuffix (g'.trace.dlen h.space) (fun j T => row Data.atom (best j T)) nodes ?_
  have space := (h.space.pull ix).extend
    ((g'.trace.suffixFoot h.space g'.order).pair (Foot.nats len))
  have input := Fast.id (fun m : Slots tr => src m.1) (fun m => .pair (x m.1)
    (.pair (row (payment (g m.1).G.n) (item tr m :: after tr m)) (row Data.atom (us m))))
  exact ((h.pull ix).comp input.fst space).improve
    ((g'.pull ix).comp input.fst space) (fun m => valid m.1) input.snd.fst input.snd.snd
    (fun m w hw => ok m.1 w ((optimize_sub _ _ _ _ _).subset hw))

end KMST.RAM
