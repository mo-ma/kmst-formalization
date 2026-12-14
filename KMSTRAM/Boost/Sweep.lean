import KMSTRAM.Boost.Arithmetic

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

theorem Problem.boostLine (h : Problem src x i) (upper : Fraction src x U) :
    Fast src x (fun j => form (Boost.Sweep.line (i j).price (U j))) :=
  h.price.run.pair (upper.sub h.price).run

theorem Problem.useBoost (h : Problem src x i) (a : Fraction src x B) (upper : Fraction src x U)
    (quota : Counter src x k) (sample : Fraction src x t) :
    Decides src x (fun j => Boost.Sweep.useFull (i j) (B j) (U j) (k j) (t j)) := by
  have pt := h.point (h.boostLine upper) sample
  exact (Decides.priceLE a.boostCut (pt.value quota)).congr (by simp [Boost.Sweep.useFull])

theorem Problem.askBoost (h : Problem src x i) (g : Problem src x u)
    (valid : ∀ j, (i j).fixed ⊆ (i j).vertices) (good : ∀ j, (u j).fixed ⊆ (u j).vertices)
    (a : Fraction src x B) (upper : Fraction src x U) (quota : Counter src x k) (sample : Fraction src x t) :
    Decides src x (fun j => (Boost.Sweep.ask (i j) (u j) (B j) (U j) (k j) (t j)).1) := by
  have test := h.useBoost a upper quota sample
  have pt := (h.pick g test).point (h.boostLine upper) sample
  have count := pt.size (fun j => picked_valid (valid j) (good j) _)
  exact (Decides.le quota.run count.run).congr (by simp [Boost.Sweep.ask,Boost.Sweep.selected_eq])

theorem Problem.boostBracket (h : Problem src x i) (g : Problem src x u)
    (valid : ∀ j, (i j).fixed ⊆ (i j).vertices) (good : ∀ j, (u j).fixed ⊆ (u j).vertices)
    (a : Fraction src x B) (upper : Fraction src x U) (quota : Counter src x k) :
    Fast src x (fun j => RAM.bracket (Boost.Sweep.bracket (i j) (u j) (B j) (U j) (k j))) := by
  let count j := Search.rounds (Boost.Sweep.prec (i j) (u j) (B j) (U j)) (i j).G.n
  let ix (m : Steps count) := m.1
  let q j := Boost.Sweep.ask (i j) (u j) (B j) (U j) (k j)
  have cut := a.boostCut.constantForm
  have c := ((h.precision (h.boostLine upper) cut).add (g.precision (h.boostLine upper) cut)).rounds h.orderRun
  refine c.bisect h.space q ?_
  intro s mid
  have arg := Fast.id (fun m : Steps count => src m.1) (trialEnv x q)
  exact ((h.pull ix).comp arg.fst s).askBoost ((g.pull ix).comp arg.fst s)
    (fun m => valid m.1) (fun m => good m.1) ((a.pull ix).comp arg.fst) ((upper.pull ix).comp arg.fst)
    ((quota.pull ix).comp arg.fst) mid

theorem Problem.boostBoundary (h : Problem src x i) (g : Problem src x u)
    (a : Fraction src x B) (upper : Fraction src x U) (quota : Counter src x k)
    (range : Fast src x (fun j => RAM.bracket (r j))) :
    Fraction src x (fun j => Boost.Sweep.boundary (i j) (u j) (B j) (U j) (k j) (r j)) := by
  have sample := range.snd.price h.space
  have cut := a.boostCut.constantForm
  have l := (h.tests (h.boostLine upper) cut quota sample).rows sample h.space
  have r := (g.tests (h.boostLine upper) cut quota sample).rows sample h.space
  exact range.intersect (l.append (l.len h.space) r (r.len h.space)) h.space

end KMST.RAM
