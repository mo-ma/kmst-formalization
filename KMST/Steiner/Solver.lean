import KMST.Steiner.Budget
import KMST.Boost.PredictionRun

namespace KMST.Steiner
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {G : Graph} {X : List Nat} {A B C : Net} {u v H t : Nat} {r : Request}

/-- Recompute the specified prefix for each index. This keeps the proof of the
loop independent of any storage for a running minimum. -/
def choices (G : Graph) (X : List Nat) (u : Nat) :=
  (List.range (rounds G.n X.length)).map (walk G X u)

def winner (G : Graph) (X : List Nat) (u : Nat) :=
  (Test.least (rent G) (choices G X u)).getD []

def solver : Boost.Predicted.Steiner := fun i X => extract i.G i.root (winner i.G X i.root)

theorem winner_spec (G : Graph) (X : List Nat) (u : Nat) :
    (∃ t, t < rounds G.n X.length ∧ walk G X u t = winner G X u) ∧
      ∀ t < rounds G.n X.length, rent G (winner G X u) ≤ rent G (walk G X u t) := by
  have first : walk G X u 0 ∈ choices G X u :=
    List.mem_map.mpr ⟨0,List.mem_range.mpr (rounds_pos _ _),rfl⟩
  obtain ⟨y,eq,_⟩ := Test.has_least (rent G) first
  obtain ⟨mem,best⟩ := Test.least_some eq
  obtain ⟨t,ht,ident⟩ := List.mem_map.mp mem
  rw [winner,eq,Option.getD_some]
  exact ⟨⟨t,List.mem_range.mp ht,ident⟩,
    fun k hk => best _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)⟩

theorem solver_spec : Boost.Predicted.ApproxSteiner solver := by
  intro i X conn _ valid root _
  obtain ⟨⟨t,_,eq⟩,best⟩ := winner_spec i.G X i.root
  have ok := (walk_ok (G := i.G) valid root t).1
  rw [eq] at ok
  obtain ⟨tree,cov,cost⟩ := extract_spec conn i.validRoot root ok.good ok.cov
  exact ⟨tree,cov,fun J h sub => Rat.le_trans cost (walk_bound conn valid root h sub best)⟩

def solve := Boost.algorithm (Boost.Predicted.repair solver)

theorem solve_193135 {k : Nat} (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    let t := solve G k
    Builds G t.vertices t.edges ∧ t.vertices.length = k ∧
      ∀ u : Tree, Builds G u.vertices u.edges → u.vertices.length = k →
        100000*t.cost ≤ 193135*u.cost :=
  Boost.Predicted.approximation solver_spec conn pos cap

end KMST.Steiner
