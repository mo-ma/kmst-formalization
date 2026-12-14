import KMSTRAM.Steiner.Prices

namespace KMST.RAM
open KMST.Steiner
set_option autoImplicit false
local instance tuneSteinerOrder : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x : ι → Data}
  {G : ι → Graph} {n k u v : ι → Nat} {X : ι → List Nat}
  {p q : ι → List Wire} {e a : ι → Wire} {r : ι → Request}
  {A B : ι → Net} {H : Nat}

theorem Foot.wireList (cap : Bound src (fun j => (p j).length)) :
    Foot src (fun j => row wire (p j)) :=
  Foot.list cap ((Foot.atom _ _).pair (Foot.atom _ _))

theorem Foot.requestNet (len : Bound src (fun j => (A j).length))
    (short : ∀ j, Steiner.Bounded (A j)) : Foot src (fun j => net (A j)) := by
  apply Foot.list len
  apply Foot.pair ((Foot.atom _ _).pair (Foot.atom _ _))
  exact Foot.wireList ((Bound.const _ (depth levels)).mono (fun m => short _ _ (item_mem A m)))

theorem GraphRun.placeRun (g : GraphRun src x G) (base : Fast src x (fun j => net (A j)))
    (key : Fast src x (fun j => request (r j))) (l : Fast src x (fun j => net (B j))) :
    Fast src x (fun j => net (place (toll (G j) (A j)) (r j) (B j))) := by
  let ix (m : Slots B) := m.1
  let f j := toll (G j) (A j)
  let pred j b := decide (f j b ≤ f j (r j))
  have arg := Fast.id (fun m : Slots B => src m.1)
    (fun m => .pair (x m.1) (request (item B m)))
  have sub := g.slots l
  have orig := arg.fst.comp (base.pull ix)
  have cmp := Decides.priceLE (sub.tollRun orig arg.snd)
    (sub.tollRun orig (arg.fst.comp (key.pull ix)))
  have left := l.dfilter g.space pred (cmp.congr (by simp [ix,pred,f]))
  have right := l.dfilter g.space (fun j b => !pred j b)
    (cmp.neg.congr (by simp [ix,pred,f]))
  have tail := key.cons right (right.len g.space)
  exact left.append (left.len g.space) tail (tail.len g.space)

theorem GraphRun.repriceRun (g : GraphRun src x G)
    (l : Fast src x (fun j => net (A j))) (short : ∀ j, Steiner.Bounded (A j)) :
    Fast src x (fun j => net (reprice (G j) (A j))) := by
  let ix (m : Slots A) := m.1
  let f j := toll (G j) (A j)
  let tail (m : Slots A) := arrange (f m.1) (after A m)
  have arg := Fast.id (fun m : Slots A => src m.1)
    (fun m => .pair (x m.1) (.pair (net (item A m :: after A m)) (net (tail m))))
  have sub := Fast.id (fun m : Slots A => src m.1)
    (fun m => .pair (.pair (x m.1) (request (item A m))) (net (tail m)))
  have len : Bound (fun m : Slots A => src m.1) (fun m => (tail m).length) :=
    (l.len g.space).after.mono (fun m => Nat.le_of_eq (arrange_perm _ _).length_eq)
  have ready (m : Slots A) : Steiner.Bounded (tail m) :=
    fun r hr => short _ _ (after_sub A m ((arrange_perm _ _).subset hr))
  have mem := (l.slots g.space).extend (Foot.requestNet len ready)
  have h := g.change ix sub.fst.fst mem
  have run := h.placeRun (sub.fst.fst.comp (l.pull ix)) sub.fst.snd sub.snd
  have data := (arg.fst.pair arg.snd.fst.uncons.fst).pair arg.snd.snd
  exact l.suffix (l.len g.space) (fun j xs => net (arrange (f j) xs))
    (Fast.nil _ _ request) (data.comp run)

end KMST.RAM
