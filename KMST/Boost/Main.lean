import KMST.Boost.Priced
import KMST.Test.Solve

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

def algorithm (repair : Repair) :=
  solve (Priced.propose Test.metricTest) (predict repair)

def GrowthScaling :=
  ∀ {i B k O}, Instance i B k O → Opening i B k → Scaling i k

def PredictionBound (repair : Repair) :=
  ∀ {i B k O}, Instance i B k O → Opening i B k → SolvesPrediction i B O repair

theorem sufficient {repair : Repair} (scale : GrowthScaling) (bound : PredictionBound repair) :
    Requirements (Priced.propose Test.metricTest) (predict repair) := by
  intro i B k O h o
  have est := Scaling.estimates (scale h o) h o
  exact ⟨est,Priced.offers Test.metric_tests h o,prediction_spec h o est (bound h o)⟩

theorem per_guess (repair : Repair) (G : Graph) (k : Nat) (g : Driver.Key) :
    (handle (Priced.propose Test.metricTest) (predict repair) G k g).2 ≤ 28 := calls _ _ _ _ _

theorem conditional_193135 {repair : Repair} (scale : GrowthScaling)
    (bound : PredictionBound repair) (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    let t := algorithm repair G k
    Builds G t.vertices t.edges ∧ t.vertices.length = k ∧
      ∀ u : Tree, Builds G u.vertices u.edges → u.vertices.length = k →
        100000*t.cost ≤ 193135*u.cost := by
  obtain ⟨tree,cost⟩ := approximation (sufficient scale bound) conn pos cap
  exact ⟨tree.tree,tree.quota,fun u bu nu => cost u ⟨bu,nu⟩⟩

end KMST.Boost
