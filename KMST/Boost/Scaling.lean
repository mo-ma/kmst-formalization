import KMST.Boost.Synchronize

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

open Augment

theorem Setup.scaling (h : Setup i B k) : Scaling i k := by
  intro j v l vs
  have p : Sync.Pairing i j v := ⟨l,h.valid⟩
  obtain ⟨n,lo⟩ := ordinary_path (i := i) h.conn
  obtain ⟨m,hi⟩ := ordinary_path (i := j) (l.setup h).conn
  have le := Sync.sync (n+m) (Nat.le_refl _) p lo hi (Sync.initial _ _ _) Rat.le_refl vs
  have eq (i : Input) : avoid i k vs =
      mass (run i).trace (retained i vs) - i.price*((i.G.n-k:Nat):Rat) := by
    unfold avoid First.value Growth.lower
    rw [← split_discount i vs]
    grind
  rw [eq j,eq i,p.graph,p.price]
  have alg (x y a b c : Rat) (le : x ≤ c*y) : x-c*a*b ≤ c*(y-a*b) := by grind
  exact alg _ _ _ _ _ le

theorem growth_scaling : GrowthScaling :=
  fun _ o => o.scaling

theorem approximation_193135 {repair : Repair} (bound : PredictionBound repair)
    (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    let t := algorithm repair G k
    Builds G t.vertices t.edges ∧ t.vertices.length = k ∧
      ∀ u : Tree, Builds G u.vertices u.edges → u.vertices.length = k →
        100000*t.cost ≤ 193135*u.cost :=
  conditional_193135 growth_scaling bound conn pos cap

end KMST.Boost
