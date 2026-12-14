import KMSTRAM.Sweep

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {u : ι → Input} {B z q : ι → Rat} {b : ι → Bool} {r : ι → Search.Result}
  {a : ι → Tree} {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel}

open Second Purchase

theorem Decides.select {α : Type} {p : ι → Prop} [DecidablePred p]
    (h : Decides src x p) (e : α → Data) {a b : ι → α}
    (yes : Fast src x (fun j => e (a j))) (no : Fast src x (fun j => e (b j))) :
    Fast src x (fun j => e (if p j then a j else b j)) :=
  (h.branch yes no).congr (by intro j;split <;> rfl)

theorem Problem.size (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices) :
    Counter src x (fun j => First.size (i j)) :=
  ⟨(h.pruned valid).fst.length,(h.pruned valid).fst.len h.space⟩

theorem Problem.line (h : Problem src x i) (a : Fraction src x B) :
    Fast src x (fun j => form (Second.line (i j).price (B j))) :=
  h.price.run.pair (a.upper.sub h.price).run

theorem Problem.pick (h : Problem src x i) (g : Problem src x u)
    (test : Decides src x (fun j => b j)) :
    Problem src x (fun j => Second.pick (i j) (u j) (b j)) := by
  refine ⟨test.select problem g.data h.data,(h.order.add g.order).mono ?_,h.space⟩
  intro j
  unfold Second.pick
  split <;> omega

theorem picked_valid {a c : Input} (left : a.fixed ⊆ a.vertices)
    (right : c.fixed ⊆ c.vertices) (b : Bool) :
    (Second.pick a c b).fixed ⊆ (Second.pick a c b).vertices := by
  cases b
  · exact left
  · exact right

theorem Problem.useFull (h : Problem src x i) (a : Fraction src x B)
    (quota : Counter src x k) (sample : Fraction src x t) :
    Decides src x (fun j => Second.useFull (i j) (B j) (k j) (t j)) := by
  have pt := h.point (h.line a) sample
  exact (Decides.priceLE a.threshold (pt.value quota)).congr (by simp [Second.useFull])

theorem Problem.ask (h : Problem src x i) (g : Problem src x u)
    (valid : ∀ j, (i j).fixed ⊆ (i j).vertices) (good : ∀ j, (u j).fixed ⊆ (u j).vertices)
    (a : Fraction src x B) (quota : Counter src x k) (sample : Fraction src x t) :
    Decides src x (fun j => (Second.ask (i j) (u j) (B j) (k j) (t j)).1) := by
  have test := h.useFull a quota sample
  have pt := (h.pick g test).point (h.line a) sample
  have count := pt.size (fun j => picked_valid (valid j) (good j) _)
  exact (Decides.le quota.run count.run).congr (by simp [Second.ask,selected_eq])

theorem Problem.secondBracket (h : Problem src x i) (g : Problem src x u)
    (valid : ∀ j, (i j).fixed ⊆ (i j).vertices) (good : ∀ j, (u j).fixed ⊆ (u j).vertices)
    (a : Fraction src x B) (quota : Counter src x k) :
    Fast src x (fun j => RAM.bracket (Second.bracket (i j) (u j) (B j) (k j))) := by
  let count j := rounds (Second.prec (i j) (u j) (B j)) (i j).G.n
  let ix (m : Steps count) := m.1
  let q j := Second.ask (i j) (u j) (B j) (k j)
  have cut := a.threshold.constantForm
  have c := ((h.precision (h.line a) cut).add (g.precision (h.line a) cut)).rounds h.orderRun
  refine c.bisect h.space q ?_
  intro s mid
  have arg := Fast.id (fun m : Steps count => src m.1) (trialEnv x q)
  exact ((h.pull ix).comp arg.fst s).ask ((g.pull ix).comp arg.fst s)
    (fun m => valid m.1) (fun m => good m.1) ((a.pull ix).comp arg.fst)
    ((quota.pull ix).comp arg.fst) mid

theorem Problem.secondBoundary (h : Problem src x i) (g : Problem src x u)
    (a : Fraction src x B) (quota : Counter src x k)
    (range : Fast src x (fun j => RAM.bracket (r j))) :
    Fraction src x (fun j => Second.boundary (i j) (u j) (B j) (k j) (r j)) := by
  have sample := range.snd.price h.space
  have cut := a.threshold.constantForm
  have l := (h.tests (h.line a) cut quota sample).rows sample h.space
  have r := (g.tests (h.line a) cut quota sample).rows sample h.space
  exact range.intersect (l.append (l.len h.space) r (r.len h.space)) h.space

end KMST.RAM
