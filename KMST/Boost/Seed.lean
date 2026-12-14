import KMST.Boost.Initial

namespace KMST.First
open Param Search Growth
set_option autoImplicit false
local instance : Tuning := numerical
variable {i : Input} {k : Nat} {B C : Rat}

theorem first_general (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (cap : k ≤ i.G.n) (high : size (atPrice i (upper B)) = i.G.n) (g : Guess explicit B C)
    (M : Nat) :
    Correct i B C k M (first i B k M) := by
  let z := atPrice i 0
  have hg : z.G = i.G := graph_eq _ _
  have hf : z.fixed = i.fixed := fixed_eq _ _
  have hc : Connected z.G := hg.symm ▸ conn
  have hv : z.fixed ⊆ z.vertices := by rw [hf,Input.vertices,hg]; exact valid
  unfold first
  dsimp only
  split
  · next h => exact h
  · next low =>
    split
    · next large =>
      have ft := (pruned_order hc hv).1
      rw [hg] at ft
      have le : value z k ≤ threshold explicit B := by unfold z;grind
      exact ⟨size z,large,ft,direct hc hv g le (Or.inr (price_eq i Rat.le_refl))⟩
    · next small =>
      have left : (query i B k 0).1 = false := by simp [query,Rat.zero_mul,low,small]
      have right : (query i B k 1).1 = true := by
        simp [query,Rat.one_mul,high,cap]
      exact locate _ M i.G.n (3*i.G.n) (fun x _ _ => query_work conn valid B k x) left right

theorem search_general (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (cap : k ≤ i.G.n) (high : size (atPrice i (upper B)) = i.G.n) (g : Guess explicit B C)
    : Valid i B C k (search i B k) := by
  have spec := first_general conn valid cap high g (digitsFor i B)
  unfold search
  cases eq : first i B k (digitsFor i B) with
  | purchase =>
    rw [eq,Correct] at spec
    refine ⟨Rat.le_refl,by decide,?_,Or.inl rfl⟩
    rw [point_eq,Rat.zero_mul]
    exact spec
  | answer t => rw [eq] at spec;exact spec
  | bracket r =>
    rw [eq,Correct] at spec
    have loc := (resolve_spec g spec.1).1
    obtain ⟨below,other⟩ := loc.decision conn
    have lo := Rat.le_trans spec.1.left loc.left
    have hi := Rat.le_trans loc.right spec.1.right
    dsimp only
    split
    · next large => exact ⟨lo,hi,below,loc.low,loc.high,loc.small,large⟩
    · next small =>
      have same := other.resolve_left small
      exact ⟨lo,hi,by rw [same];exact Rat.le_refl,Or.inr ⟨same,loc.low,loc.small⟩⟩

end KMST.First

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

open Param Search

theorem Setup.initial (h : Setup i B k) (room : k ≤ i.G.n) :
    First.Valid i (seedBudget B) (seedBudget B) k (First.search i (seedBudget B) k) := by
  have high := (seed_high h.pos).1
  have eq := price_eq i (Rat.le_trans h.rho_bound.1 (Rat.le_of_lt high))
  have enough : size (atPrice i (upper (seedBudget B))) = i.G.n :=
    (high_prune (short_at h.short _) (by rw [eq];exact high)).2.trans
      (congrArg Graph.n (graph_eq _ _))
  exact search_general h.conn h.valid room enough (seed_guess h.pos)

end KMST.Boost
