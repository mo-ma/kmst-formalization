import KMSTRAM.Boost.Attempt

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

theorem Problem.assigned (h : Problem src x i) (nodes : Fast src x (fun j => row Data.atom (vs j))) :
    Fraction src x (fun j => mass (run (i j)).trace (Growth.assigned (i j) (vs j))) := by
  let tr j := (run (i j)).trace
  let ix (m : Slots tr) := m.1
  have arg := Fast.id (fun m : Slots tr => src m.1)
    (fun m => .pair (x m.1) (payment (i m.1).G.n (item tr m)))
  have sub := (h.pull ix).comp arg.fst (h.trace.dslots h.space)
  have mem := Decides.mem arg.snd.fst.fst (arg.fst.comp (nodes.pull ix)) ((nodes.len h.space).pull ix)
  exact h.trace.traceMass h.space (fun j => Growth.assigned (i j) (vs j))
    (((sub.notRoot arg.snd.fst).and mem).congr (by simp [Growth.assigned,tr,ix]))

theorem Problem.reward (h : Problem src x i) (nodes : Fast src x (fun j => row Data.atom (vs j))) :
    Fraction src x (fun j => Boost.reward (i j) (vs j)) := by
  let ix (m : Slots vs) := m.1
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have mem := Decides.mem arg.snd (arg.fst.comp (h.fixed.pull ix)) ((h.fixed.len h.space).pull ix)
  exact h.assigned (nodes.filter (nodes.len h.space) (fun j w => decide (w ∉ (i j).fixed))
    (mem.neg.congr (by simp [ix])))

theorem Problem.reserve (h : Problem src x i) (cost : Fraction src x B) :
    Fraction src x (fun j => Boost.reserve (i j) (B j)) :=
  (h.assigned h.fixed).div cost.boostUnit

theorem Problem.credit (h : Problem src x i) (cost : Fraction src x B)
    (data : Fast src x (fun j => tree (a j))) :
    Fraction src x (fun j => (Boost.quote (i j) (B j) (a j)).credit) :=
  (h.reward data.fst).div cost.boostUnit

theorem Fraction.weight (c : Fraction src x B) :
    Fraction src x (fun j => Boost.weight (B j)) :=
  (Fraction.const _ _ (965/1000)).mul c

theorem Fraction.tilt (c : Fraction src x v) (s : Space src x) :
    Fraction src x (fun j => Boost.tilt (v j)) :=
  (Fraction.const _ _ (1275/10000)).mul (c.low (.const _ _ (1/5)) s)

theorem Problem.profit {tr : ι → Trace} (h : Problem src x i) (g' : Problem src x g)
    (valid : ∀ j, (g j).fixed ⊆ (g j).vertices) (inc : Fraction src x v)
    (history : Fast src x (fun j => row (payment (g j).G.n) (tr j)))
    (nodes : Fast src x (fun j => row Data.atom (vs j))) (ok : ∀ j, ∀ w ∈ vs j, w < (g j).G.n) :
    Fraction src x (fun j => Boost.profit (i j) (g j) (v j) (tr j) (vs j)) := by
  let ix (m : Slots tr) := m.1
  have arg := Fast.id (fun m : Slots tr => src m.1)
    (fun m => .pair (x m.1) (payment (g m.1).G.n (item tr m)))
  have sub := (g'.pull ix).comp arg.fst (history.dslots h.space)
  have test := sub.discountTest (fun m => valid m.1) (arg.fst.comp (nodes.pull ix))
    (fun m => ok m.1) arg.snd.fst
  have val := history.traceMass h.space (fun j => Growth.discount (g j) (vs j)) test
  exact (((Fraction.const _ _ 1).add (inc.tilt h.space)).mul (h.reward nodes)).sub val

end KMST.RAM
