import KMSTRAM.Boost.Survivors
import KMSTRAM.Boost.Main

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false
local instance tuneSteiner : Tuning := numerical

variable {ι κ α : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {t : ι → Rat} {h : ι → Growth.State} {f : ι → Funding}
  {v n : ι → Nat} {xs : ι → List α} {e : α → Data} {a : ι → Resource}
  {b : ι → Alarm} {vs : ι → List Nat}

open Boost.Predicted

/-- Uniform polynomial-time construction of a tree on the given terminals. -/
def SteinerFast (solve : Steiner) :=
  ∀ {ι : Type} {src : ι → List Nat} {x : ι → Data} {i : ι → Input} {vs : ι → List Nat},
    PremiumJob src x i → Fast src x (fun j => row Data.atom (vs j)) →
    (∀ j, vs j ⊆ (i j).vertices) → (∀ j, (i j).root ∈ vs j) → (∀ j, (vs j).Nodup) →
    Fast src x (fun j => tree (solve (i j) (vs j)))

theorem repairFast {solve : Steiner} (fast : SteinerFast solve) :
    RepairFast (repair solve) := by
  intro ι src x i vs r pred _
  let j m := bare (i m)
  let rate m := Boost.Predicted.budget (i m) (vs m)
  have input : PremiumJob src x j := ⟨r.bare,fun m =>
    List.cons_subset.mpr ⟨List.mem_range.mpr (i m).validRoot,List.nil_subset _⟩,r.conn,r.full⟩
  have endState := input.grow (f := rate) (r.balances pred)
  have first := input.firstTree (f := rate) input.valid endState
  have second := fast input (input.listLive (f := rate) endState)
    (fun m _ hw => (alive_iff (f := rate m) (i := j m) |>.mp hw).1)
    (fun m => root_alive (f := rate m) (j m))
    (fun m => List.nodup_range.sublist List.filter_sublist)
  exact first.pair second

theorem steinerPredictor {solve : Steiner} (approx : ApproxSteiner solve)
    (fast : SteinerFast solve) : Predictor (repair solve) :=
  ⟨prediction approx,repairFast fast⟩

end KMST.RAM
