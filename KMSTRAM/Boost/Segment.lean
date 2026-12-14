import KMSTRAM.Boost.Select
import KMSTRAM.Buy

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

open Purchase

theorem Fast.adjacentBase (base : Fast src x (fun j => row parcel (ds j))) (list : Fast src x (fun j => row parcel (ps j))) (s : Space src x) :
    Fast src x (fun j => row adjacency (RAM.adjacent (ds j) (ps j))) := by
  let ix (m : Slots ps) := m.1
  have arg := Fast.id (fun m : Slots ps => src m.1) (indexed x parcel ps)
  have len := list.len s
  have earlier := (arg.fst.fst.comp (list.pull ix)).take arg.snd (len.pull ix)
  have chain := (arg.fst.fst.comp (base.pull ix)).dappend earlier (list.indexedSpace s)
  have all := list.mapIdx len adjacency (fun j m p => (ds j ++ (ps j).take m,p)) (chain.pair arg.fst.snd)
  exact all.congr (by simp [RAM.adjacent])

theorem Problem.boostScan (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (base : Fast src x (fun j => row parcel (ds j)))
    (list : Fast src x (fun j => row parcel (ps j))) :
    Fast src x (fun j => optional adjacency (Second.scan (i j) (k j) (ds j) (ps j))) := by
  let l j := adjacent (ds j) (ps j)
  let ix (m : Slots l) := m.1
  have pairs := base.adjacentBase list h.space
  have arg := Fast.id (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (adjacency (item l m)))
  have sub := (h.pull ix).comp arg.fst (pairs.slots h.space)
  have test := sub.crossing (fun m => valid m.1) ((quota.pull ix).comp arg.fst) arg.snd.fst arg.snd.snd
  have hit := pairs.find (pairs.len h.space) (fun j a =>
    decide (Second.crossing (i j) (k j) a.1 a.2)) (test.congr (by simp [ix,l]))
  exact hit.congr (by intro j;rw [scan_eq])

theorem Problem.segment (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (base : Fast src x (fun j => row parcel (ds j)))
    (list : Fast src x (fun j => row parcel (ps j))) :
    Fast src x (fun j => tree (Boost.segment (i j) (k j) (ds j) (ps j))) := by
  let v j := Second.scan (i j) (k j) (ds j) (ps j)
  have found := h.boostScan valid quota base list
  refine found.byOption (fun j o => tree (match o with
    | none => ⟨[],[]⟩
    | some (ps,p) => Purchase.restore (i j) (ps ++ [p]) (Moving.solve (i j) ps p (k j)) (k j)))
    (Fast.fixed _ _ (tree ⟨[],[]⟩)) ?_
  let ix (m : Present v) := m.val
  have arg := Fast.id (fun m : Present v => src m.val)
    (fun m => .pair (x m.val) (adjacency (payloadOf v m)))
  have sub := (h.pull ix).comp arg.fst (found.present h.space)
  have cap := (quota.pull ix).comp arg.fst
  have solve := sub.moving (fun m => valid m.val) cap arg.snd.fst arg.snd.snd
  exact sub.restore (arg.snd.fst.addParcel arg.snd.snd sub.space) solve cap

theorem Problem.singleRun (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (seq : Fast src x (fun j => row parcel (ps j)))
    (ok : ∀ j, Checked (i j) (ps j)) :
    Fast src x (fun j => tree (Boost.single (i j) (k j) (ps j))) := by
  have f := h.netEach valid (Fast.nil _ _ parcel) (by intro j p hp;cases hp) seq ok
  exact h.segment valid quota (Fast.nil _ _ parcel) (seq.orderBy h.space f)

end KMST.RAM
