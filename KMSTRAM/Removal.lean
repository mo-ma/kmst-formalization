import KMSTRAM.GapData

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

theorem remove_count (F : Tree) (H : List Site) (Z : List Nat) (D C : List Site) :
    (Bridge.removeList F H Z D C).length ≤ C.length := by
  induction C with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [Bridge.removeList,List.length_append,List.length_cons,Bridge.removeOne]
    split <;> simp <;> omega

theorem remove_ok {F : Tree} {H D C : List Site} {Z : List Nat} {N : Nat} {p : Gap}
    (h : Inside N F) (valid : ∀ v ∈ Z, v < N)
    (mem : p ∈ Bridge.removeList F H Z D C) : GapOK N p := by
  induction C with
  | nil => contradiction
  | cons c cs ih =>
    rw [Bridge.removeList] at mem
    rcases List.mem_append.mp mem with hit|rest
    · unfold Bridge.removeOne at hit
      split at hit
      · contradiction
      · next v eq =>
        obtain rfl := List.mem_singleton.mp hit
        exact ⟨h,valid,(peel_inside h (cs ++ D) Z F.vertices.length).1.valid _
          (List.mem_of_find?_eq_some eq)⟩
    · exact ih rest

theorem Foot.sites (cap : Bound src n) (count : Bound src (fun j => (cs j).length)) :
    Foot src (fun j => row (siteData (n j)) (cs j)) :=
  Foot.dlist (e := fun j => siteData (n j)) count
    (Foot.site (cap.pull (fun u : Slots cs => u.1)) (item cs))

theorem Fast.removeList (b : Fast src x (fun j => tree (a j)))
    (family : Fast src x (fun j => row (siteData (n j)) (hs j)))
    (list : Fast src x (fun j => row Data.atom (z j)))
    (d : Fast src x (fun j => row (siteData (n j)) (ds j)))
    (l : Fast src x (fun j => row (siteData (n j)) (cs j)))
    (cap : Bound src n) (s : Space src x) (inside : ∀ j, Inside (n j) (a j))
    (valid : ∀ j, ∀ v ∈ z j, v < n j) :
    Fast src x (fun j => row (gapData (n j)) (Bridge.removeList (a j) (hs j) (z j) (ds j) (cs j))) := by
  let rest j := Bridge.removeList (a j) (hs j) (z j) (ds j)
  let ix (u : Slots cs) := u.1
  let suffix_ (u : Slots cs) := item cs u :: after cs u
  have len := l.dlen s
  have total : Bound (fun u : Slots cs => src u.1) (fun u => (suffix_ u).length) :=
    (len.after.add (.const _ 1)).mono (by simp [suffix_])
  have mem := (s.pull ix).extend (Foot.sites (cap.pull ix) total)
  have arg := Fast.id (fun u : Slots cs => src u.1)
    (fun u => .pair (x u.1) (row (siteData (n u.1)) (suffix_ u)))
  have parts := arg.snd.duncons
  have joined := parts.snd.dappend (arg.fst.comp (d.pull ix)) mem
  have one := (arg.fst.comp (b.pull ix)).removeOne (arg.fst.comp (family.pull ix))
    (arg.fst.comp (list.pull ix)) parts.fst joined (cap.pull ix) mem
    (fun u => inside u.1) (fun u => valid u.1)
  refine l.dsuffix len (fun j us => row (gapData (n j)) (rest j us))
    (Fast.fixed _ _ (.pair (.atom 0) (.atom 0))) ?_
  have both := Fast.id (fun u : Slots cs => src u.1) (fun u => .pair (x u.1)
    (.pair (row (siteData (n u.1)) (suffix_ u)) (row (gapData (n u.1)) (rest u.1 (after cs u)))))
  have head := (both.fst.pair both.snd.fst).comp one
  exact head.djoin both.snd.snd (one.dlen mem) (len.after.mono (fun _ => remove_count _ _ _ _ _))

end KMST.RAM
