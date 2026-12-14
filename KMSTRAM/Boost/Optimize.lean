import KMSTRAM.Boost.Reward
import KMSTRAM.StoredRows

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

theorem cells_drop {α : Type} (e : α → Data) (l : List α) (k : Nat) :
    cells (row e (l.drop k)) ≤ cells (row e l) := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.drop_succ_cons]
      conv => rhs;rw [row,cells,cells,cells]
      have := ih k
      omega

theorem Fast.suffixFoot {tr : ι → Trace}
    (history : Fast src x (fun j => row (payment (n j)) (tr j)))
    (s : Space src x) (ord : Bound src n) :
    Foot (fun m : Slots tr => src m.1)
      (fun m => row (payment (n m.1)) (item tr m :: after tr m)) := by
  let ix (m : Slots tr) := m.1
  have all : Foot src (fun j => row (payment (n j)) (tr j)) :=
    Foot.dlist (e := fun j => payment (n j)) (history.dlen s)
      ((Foot.site (ord.pull ix) (fun m => (item tr m).1)).pair
        (history.dslots s).snd.snd.number)
  apply Bound.mono (all.pull ix)
  intro m
  dsimp only [ix]
  rw [at_slot]
  exact cells_drop _ _ _

theorem optimize_sub (i g : Input) (v : Rat) (vs : List Nat) (T : Trace) :
    (Boost.optimize i g v vs T).Sublist vs := by
  induction T with
  | nil => exact List.Sublist.refl _
  | cons p T ih =>
    rw [Boost.optimize,Boost.update]
    split
    · exact (List.filter_sublist).trans ih
    · exact ih

theorem Fast.sideFilter {d : ι → Site} (nodes : Fast src x (fun j => row Data.atom (vs j)))
    (site : Fast src x (fun j => siteData (n j) (d j)))
    (ord : Bound src n) (s : Space src x) (ok : ∀ j, ∀ w ∈ vs j, w < n j) :
    Fast src x (fun j => row Data.atom ((vs j).filter (d j).side)) ∧
    Fast src x (fun j => row Data.atom ((vs j).filter (fun w => !(d j).side w))) := by
  let ix (m : Slots vs) := m.1
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have test := (arg.fst.comp (site.pull ix)).testSide (ord.pull ix) arg.snd
    (fun m => ok m.1 _ (item_mem vs m))
  exact ⟨nodes.filter (nodes.len s) _ test,
    nodes.filter (nodes.len s) _ (test.neg.congr (by simp [ix]))⟩

end KMST.RAM
