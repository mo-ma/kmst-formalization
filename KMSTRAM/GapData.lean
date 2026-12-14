import KMSTRAM.Permissions

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {a b : ι → Tree} {v : ι → Nat} {cs ds hs : ι → List Site} {c : ι → Site}
  {z vs : ι → List Nat} {g : ι → Closure.Gap} {gs : ι → List Closure.Gap}

open Closure

def gapData (n : Nat) (p : Gap) :=
  Data.pair (tree p.F) (.pair (row (siteData n) p.D) (.pair (row (siteData n) p.H)
    (.pair (row Data.atom p.Z) (.atom p.z))))

structure GapOK (n : Nat) (p : Gap) : Prop where
  inside : Inside n p.F
  fixed : ∀ v ∈ p.Z, v < n
  new : p.z < n

theorem Fast.dsingle {α : Type} {e : ι → α → Data} {u : ι → α}
    (h : Fast src x (fun j => e j (u j))) : Fast src x (fun j => row (e j) [u j]) :=
  Fast.dcons (a := u) (e := e) h (Fast.fixed _ _ (.pair (.atom 0) (.atom 0))) (Bound.const _ 0)

theorem Fast.byOption {α : Type} {e : α → Data} {o : ι → Option α}
    (h : Fast src x (fun j => optional e (o j))) (f : ι → Option α → Data)
    (absent : Fast src x (fun j => f j none))
    (present : Fast (fun u : Present o => src u.val)
      (fun u => .pair (x u.val) (e (payloadOf o u))) (fun u => f u.val (Option.some (payloadOf o u)))) :
    Fast src x (fun j => f j (o j)) := by
  refine h.isSome.casesOn ?_ ?_
  · let ix (u : Present o) := u.val
    have val := (h.pull ix).get (fun u => u.property)
    refine (((Fast.id _ _).pair val).comp present).congr ?_
    intro u
    exact congrArg (f u.val) (payload_eq o u).symm
  · exact (absent.pull (fun u : {j // ¬(o j).isSome} => u.val)).congr
      (fun u => congrArg (f u.val) (Option.not_isSome_iff_eq_none.mp u.property).symm)

theorem Fast.removeOne (b : Fast src x (fun j => tree (a j)))
    (family : Fast src x (fun j => row (siteData (n j)) (hs j)))
    (list : Fast src x (fun j => row Data.atom (z j)))
    (site : Fast src x (fun j => siteData (n j) (c j)))
    (l : Fast src x (fun j => row (siteData (n j)) (ds j)))
    (cap : Bound src n) (s : Space src x) (inside : ∀ j, Inside (n j) (a j))
    (valid : ∀ j, ∀ v ∈ z j, v < n j) :
    Fast src x (fun j => row (gapData (n j)) (Bridge.removeOne (a j) (hs j) (z j) (c j) (ds j))) := by
  let xs j := (Closure.close (a j) (ds j) (z j)).vertices
  let hit j := (xs j).find? (c j).side
  let p j v := Gap.mk (a j) (c j :: ds j) (hs j) (z j) v
  have vertices := (b.close l list cap s inside valid).fst
  have pick := vertices.find (vertices.len s) (fun j => (c j).side) (by
    let ix (u : Slots xs) := u.1
    have arg := Fast.id (fun u : Slots xs => src u.1) (fun u => .pair (x u.1) (.atom (item xs u)))
    exact (arg.fst.comp (site.pull ix)).testSide (cap.pull ix) arg.snd
      (fun u => (peel_inside (inside u.1) (ds u.1) (z u.1) (a u.1).vertices.length).1.valid
        _ (item_mem xs u)))
  have dl := Fast.dcons (a := c) (e := fun j => siteData (n j)) site l (l.dlen s)
  have pack := b.pair (dl.pair (family.pair list))
  refine pick.byOption (fun j o => row (gapData (n j))
    (match o with | none => [] | Option.some v => [p j v])) (Fast.fixed _ _ (.pair (.atom 0) (.atom 0))) ?_
  let ix (u : Present hit) := u.val
  have arg := Fast.id (fun u : Present hit => src u.val)
    (fun u => .pair (x u.val) (.atom (payloadOf hit u)))
  have z := arg.fst.comp (pack.pull ix)
  exact Fast.dsingle (e := fun u : Present hit => gapData (n u.val))
    (u := fun u => p u.val (payloadOf hit u))
    (z.fst.pair (z.snd.fst.pair (z.snd.snd.fst.pair (z.snd.snd.snd.pair arg.snd))))

end KMST.RAM
