import KMSTRAM.Quantify

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {es : ι → List Edge} {f : ι → Edge} {a : ι → Tree}

open Closure

theorem Fast.eraseEdge (l : Fast src x (fun j => row edge (es j)))
    (aRun : Fast src x (fun j => edge (f j))) (s : Space src x) :
    Fast src x (fun j => row edge ((es j).erase (f j))) := by
  let ix (m : Slots es) := m.1
  have slot := Fast.id (fun m : Slots es => src m.1) (fun m => .pair (x m.1) (edge (item es m)))
  have eq := Decides.edgeEq slot.snd (slot.fst.comp (aRun.pull ix)) (l.slots s)
  have len := l.len s
  refine l.suffix len (fun j us => row edge (us.erase (f j))) (Fast.nil _ _ edge) ?_
  have arg := Fast.id (fun m : Slots es => src m.1) (fun m => .pair (x m.1)
    (.pair (row edge (item es m :: after es m)) (row edge ((after es m).erase (f m.1)))))
  have parts := arg.snd.fst.uncons
  have pass := eq.comp (arg.fst.pair parts.fst)
  have more := Fast.cons (a := item es) parts.fst arg.snd.snd
    (len.after.mono (by intro m;exact List.length_erase_le))
  refine (pass.branch parts.snd more).congr ?_
  intro m
  by_cases h : item es m = f m.1
  · simp [ix,h]
  · simp [ix,h,List.erase_cons_tail]

theorem flood_eq (b : Tree) (l : List Edge) (k : Nat) :
    flood k l b.vertices = (Metric.extendTree k l b).vertices := by
  induction k generalizing b l with
  | zero => rfl
  | succ k ih =>
    rw [flood,Metric.extendTree]
    cases l.find? (Metric.crosses b.vertices) with
    | none => rfl
    | some e => exact ih (attach b.vertices e b) _

def shoreList (a : Tree) (f : Edge) :=
  (Metric.extract a.edges.length f.u (a.edges.erase f)).vertices

theorem shore_eq (a : Tree) (f : Edge) : shore a f = mark (shoreList a f) := by
  rw [shore,flood_eq (b := ⟨[f.u],[]⟩)]
  rfl

theorem Fast.shore (b : Fast src x (fun j => tree (a j)))
    (key : Fast src x (fun j => edge (f j))) (s : Space src x) :
    Fast src x (fun j => row Data.atom (shoreList (a j) (f j))) := by
  have l := b.snd.eraseEdge key s
  exact (l.extract (l.len s) b.snd.length (b.snd.len s) key.fst).fst

theorem Fast.replaceEdge {g : ι → Edge} (b : Fast src x (fun j => tree (a j)))
    (old : Fast src x (fun j => edge (f j))) (new : Fast src x (fun j => edge (g j)))
    (s : Space src x) :
    Fast src x (fun j => tree (Closure.replaceEdge (a j) (f j) (g j))) := by
  have l := b.snd.eraseEdge old s
  exact b.fst.pair (Fast.cons (a := g) new l (l.len s))

end KMST.RAM
