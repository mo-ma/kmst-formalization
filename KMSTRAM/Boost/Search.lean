import KMSTRAM.Boost.Combine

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

def conclude (repair : Boost.Repair) (i : Input) (k : Nat) (B : Rat) :
    Tree ⊕ Boost.Bracket Tree → Tree
  | .inl t => t
  | .inr b => Boost.combine (Boost.predict repair) i B k b.small b.large

def iteration (repair : Boost.Repair) (i : Input) (k : Nat) (B : Rat) (n : Nat) (l r : Rat) :=
  conclude repair i k B (Boost.loop (response repair i k B) n
    (endpoint i B l) (endpoint i B r)).1

theorem PremiumJob.iterationRun (h : PremiumJob src x i) (solver : Predictor repair)
    (quota : Counter src x k) (cost : Fraction src x B) (n : Nat) (l r : Rat) :
    Fast src x (fun j => tree (iteration repair (i j) (k j) (B j) n l r)) := by
  induction n generalizing l r with
  | zero => exact h.combine solver quota cost l r
  | succ n ih =>
    let m := (l+r)/2
    have trial := h.query solver quota cost m
    have cut := Decides.price (h.credit cost (h.prize m).1) (.const _ _ Boost.a)
    refine (trial.defaultVal (cut.select tree (ih m r) (ih l m))).congr ?_
    intro j
    unfold iteration
    rw [Boost.loop]
    dsimp only [endpoint,m]
    cases eq : response repair (i j) (k j) (B j) ((l+r)/2) with
    | inl => rfl
    | inr o =>
      rw [response_offer eq]
      dsimp only [endpoint]
      split <;> rfl

theorem PremiumJob.runPremiums (h : PremiumJob src x i) (solver : Predictor repair)
    (quota : Counter src x k) (cost : Fraction src x B) :
    Fast src x (fun j => tree
      (Boost.runPremiums premium (Boost.predict repair) (i j) (B j) (k j)).1) := by
  have start := h.query solver quota cost 0
  have last := h.query solver quota cost top
  have run := h.iterationRun solver quota cost 26 0 top
  refine (start.defaultVal (last.defaultVal run)).congr ?_
  intro j
  change _ = tree (conclude repair (i j) (k j) (B j)
    (Boost.search (response repair (i j) (k j) (B j))).1)
  rw [Boost.search]
  cases eq : response repair (i j) (k j) (B j) 0 with
  | inl => rfl
  | inr o =>
    rw [response_offer eq]
    cases endEq : response repair (i j) (k j) (B j) top with
    | inl => rfl
    | inr o =>
      rw [response_offer endEq]
      rfl

end KMST.RAM
