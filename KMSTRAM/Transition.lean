import KMSTRAM.Insert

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

variable {u w : ι → Input} {f : ι → Edge} {move : ι → Move}

theorem Fast.dbyOption {α : Type} {e : ι → α → Data} {o : ι → Option α}
    (h : Fast src x (fun j => optional (e j) (o j))) (fn : ι → Option α → Data)
    (absent : Fast src x (fun j => fn j none))
    (present : Fast (fun u : Present o => src u.val)
      (fun u => .pair (x u.val) (e u.val (payloadOf o u))) (fun u => fn u.val (Option.some (payloadOf o u)))) :
    Fast src x (fun j => fn j (o j)) := by
  refine h.dsome.casesOn ?_ ?_
  · let ix (u : Present o) := u.val
    have val := (h.pull ix).dget (fun u => u.property)
    refine (((Fast.id _ _).pair val).comp present).congr ?_
    intro u
    exact congrArg (fn u.val) (payload_eq o u).symm
  · exact (absent.pull (fun u : {j // ¬(o j).isSome} => u.val)).congr
      (fun u => congrArg (fn u.val) (Option.not_isSome_iff_eq_none.mp u.property).symm)

theorem Fast.dpresent {α : Type} {e : ι → α → Data} {o : ι → Option α}
    (h : Fast src x (fun j => optional (e j) (o j))) (s : Space src x) :
    Space (fun u : Present o => src u.val)
      (fun u => .pair (x u.val) (e u.val (payloadOf o u))) := by
  let ix (u : Present o) := u.val
  have val := (h.pull ix).dget (fun u => u.property)
  exact ((Fast.id _ _).pair val).space (s.pull ix)

theorem Fast.chooseGap (l : Fast src x (fun j => row (gapData (n j)) (gs j)))
    (cap : Bound src n) (s : Space src x) (quota : Counter src x k)
    (ok : ∀ j, ∀ p ∈ gs j, GapOK (n j) p) :
    Fast src x (fun j => tree (Bridge.choose (k j) (gs j))) := by
  let ix (m : Slots gs) := m.1
  have arg := Fast.id (fun m : Slots gs => src m.1)
    (fun m => .pair (x m.1) (gapData (n m.1) (item gs m)))
  have sub : GapTask _ _ _ (item gs) :=
    ⟨arg.snd,cap.pull ix,l.dslots s,fun m => ok m.1 _ (item_mem gs m)⟩
  have test := sub.fits ((quota.pull ix).comp arg.fst)
  have pick := l.dfind (l.dlen s) (fun j p => decide (Bridge.Fits (k j) p)) (test.congr (by simp [ix]))
  let hit j := (gs j).find? (fun p => decide (Bridge.Fits (k j) p))
  refine pick.dbyOption (fun j o => tree (match o with
    | none => ⟨[],[]⟩ | Option.some p => p.output (k j))) (Fast.fixed _ _ (tree ⟨[],[]⟩)) ?_
  let jj (m : Present hit) := m.val
  have env := Fast.id (fun m : Present hit => src m.val)
    (fun m => .pair (x m.val) (gapData (n m.val) (payloadOf hit m)))
  have task : GapTask _ _ _ (payloadOf hit) := ⟨env.snd,cap.pull jj,pick.dpresent s,
    fun m => ok m.val _ (List.mem_of_find?_eq_some (payload_eq hit m))⟩
  exact task.output ((quota.pull jj).comp env.fst)

theorem Problem.transition (r : Problem src x i) (l : Problem src x u) (h : Problem src x w)
    (lo : ∀ j, (u j).G.n = (i j).G.n) (hi : ∀ j, (w j).G.n = (i j).G.n)
    (valid : ∀ j, (i j).fixed ⊆ (i j).vertices) (quota : Counter src x k) :
    Fast src x (fun j => tree (Bridge.transition (i j) (u j) (w j) (k j))) :=
  (r.route l h lo hi valid).chooseGap r.order r.space quota
    (fun j _ hp => route_ok (valid j) (lo j) (hi j) hp)

end KMST.RAM
