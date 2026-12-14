import KMSTRAM.Boost.Search

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

variable {repair : Boost.Repair}
open Boost (Endpoint quote ask predict reserve weight top)

theorem PremiumJob.continueAt (h : PremiumJob src x i) (solver : Predictor repair)
    (quota : Counter src x k) (cost : Fraction src x B)
    (price : Fraction src x z) (sample : Fraction src x t) :
    Fast src x (fun j => tree (Boost.continueAt premium (Boost.predict repair)
      (i j) (B j) (k j) (z j) (t j)).1) := by
  have line := ((Fraction.const _ _ Boost.scaleFirst).mul cost).priceLine
  have u := h.point line price
  have next : PremiumJob src x (fun j => point (i j) (Boost.firstLine (B j)) (z j)) :=
    ⟨u,h.valid,h.conn,h.full⟩
  have small := Decides.lt (u.size h.valid).run quota.run
  have prior := h.point line sample
  have trans := u.transition prior u (fun _ => rfl) (fun _ => rfl) h.valid quota
  have last := trans.orderTree h.data.snd.fst h.space
  refine (small.branch (next.runPremiums solver quota cost) last).congr ?_
  intro j
  dsimp only [Boost.continueAt,Boost.firstLine,Boost.seedBudget]
  split <;> rfl

theorem PremiumJob.candidate (h : PremiumJob src x i) (solver : Predictor repair)
    (quota : Counter src x k) (cost : Fraction src x B) :
    Fast src x (fun j => tree (Boost.candidate premium (Boost.predict repair) (i j) (B j) (k j)).1) := by
  let start j := First.sweep (i j) (Boost.seedBudget (B j)) (k j)
  have out := h.sweep h.valid ((Fraction.const _ _ Boost.scaleFirst).mul cost) quota
  have unpack := out.congr (z := fun j => .pair (.atom (Instance.need (start j))) (Instance.body (start j)))
    (by intro j;change sweepData (start j) = _;dsimp only;cases start j <;> rfl)
  refine (Decides.eq unpack.fst (Fast.const _ _ 1)).casesOn ?_ ?_
  · let ix (m : {j // Instance.need (start j) = 1}) := m.val
    let p m := Instance.params (start (ix m))
    have eq m : start (ix m) = .purchase (p m).1 (p m).2 := by
      have yes : Instance.need (start (ix m)) = 1 := m.property
      unfold p
      cases e : start (ix m) <;> first | rfl | (rw [e] at yes;contradiction)
    have pair := (unpack.snd.pull ix).congr (z := fun m => .pair (fraction (p m).1)
      (fraction (p m).2)) (by intro m;rw [eq];rfl)
    have sub : PremiumJob (fun m => src (ix m)) (fun m => x (ix m)) (fun m => i (ix m)) :=
      ⟨h.toProblem.pull ix,fun m => h.valid m.val,fun m => h.conn m.val,fun m => h.full m.val⟩
    have run := sub.continueAt solver (quota.pull ix) (cost.pull ix)
      (pair.fst.price sub.space) (pair.snd.price sub.space)
    refine run.congr ?_
    intro m
    have e := eq m
    unfold start ix at e
    rw [Boost.candidate,e]
  · refine (unpack.snd.pull (fun m : {j // ¬ Instance.need (start j) = 1} => m.val)).congr ?_
    intro m
    have no := m.property
    unfold start at *
    rw [Boost.candidate]
    cases eq : First.sweep (i m.val) (Boost.seedBudget (B m.val)) (k m.val) <;>
      first | rfl | (rw [eq] at no;contradiction)

end KMST.RAM
