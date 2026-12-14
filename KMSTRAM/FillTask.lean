import KMSTRAM.Route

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

open Closure.Gap
variable {ls : ι → List Nat} {w r : ι → Nat} {tr : ι → Trial} {f : ι → Edge}

structure GapTask (src : ι → List Nat) (x : ι → Data) (n : ι → Nat) (g : ι → Gap) : Prop where
  data : Fast src x (fun j => gapData (n j) (g j))
  cap : Bound src n
  space : Space src x
  ok : ∀ j, GapOK (n j) (g j)

structure Fill (src : ι → List Nat) (x : ι → Data) (n : ι → Nat)
    (g : ι → Gap) (ls : ι → List Nat)  : Prop extends GapTask src x n g where
  list : Fast src x (fun j => row Data.atom (ls j))
  valid : ∀ j, ∀ v ∈ ls j, v < n j

theorem GapTask.change (h : GapTask src x n g) (ix : κ → ι) {arg : κ → Data}
    (prev : Fast (fun j => src (ix j)) arg (fun j => x (ix j))) (s : Space (fun j => src (ix j)) arg) :
    GapTask (fun j => src (ix j)) arg (fun j => n (ix j)) (fun j => g (ix j)) :=
  ⟨prev.comp (h.data.pull ix),h.cap.pull ix,s,fun j => h.ok (ix j)⟩

theorem GapTask.small (h : GapTask src x n g) :
    Fast src x (fun j => tree (g j).small) :=
  h.data.fst.close h.data.snd.fst h.data.snd.snd.snd.fst h.cap h.space
    (fun j => (h.ok j).inside) (fun j => (h.ok j).fixed)

theorem GapTask.large (h : GapTask src x n g) :
    Fast src x (fun j => tree (g j).large) := by
  have pair := h.data.snd.snd.snd
  have z := Fast.cons (a := fun j => (g j).z) pair.snd pair.fst (pair.fst.len h.space)
  exact h.data.fst.close h.data.snd.fst z h.cap h.space
    (fun j => (h.ok j).inside) (fun j => List.forall_mem_cons.mpr ⟨(h.ok j).new,(h.ok j).fixed⟩)

theorem GapTask.fits (h : GapTask src x n g) (quota : Counter src x k) :
    Decides src x (fun j => Bridge.Fits (k j) (g j)) :=
  (Decides.le h.small.fst.length quota.run).and (Decides.le quota.run h.large.fst.length)

theorem Fast.marked (h : Fast src x (fun j => tree (a j)))
    (list : Fast src x (fun j => row Data.atom (ls j))) (s : Space src x) :
    Fast src x (fun j => tree (Growth.restrict (a j) (mark (ls j)))) := by
  let vs j := (a j).vertices
  let es j := (a j).edges
  have left := h.fst.filter (h.fst.len s) (fun j => mark (ls j)) (by
    let ix (m : Slots vs) := m.1
    have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
    exact (Decides.mem arg.snd (arg.fst.comp (list.pull ix))
      ((list.len s).pull ix)).congr (by simp [ix,vs]))
  refine left.pair (h.snd.filter (h.snd.len s) (fun j => Growth.internal (mark (ls j))) ?_)
  let ix (m : Slots es) := m.1
  have arg := Fast.id (fun m : Slots es => src m.1) (fun m => .pair (x m.1) (edge (item es m)))
  have us := arg.fst.comp (list.pull ix)
  have cap := (list.len s).pull ix
  exact ((Decides.mem arg.snd.fst us cap).and
    (Decides.mem arg.snd.snd.fst us cap)).congr (by simp [Growth.internal,ix,es])

theorem Fill.change (h : Fill src x n g ls) (ix : κ → ι) {arg : κ → Data}
    (prev : Fast (fun j => src (ix j)) arg (fun j => x (ix j))) (s : Space (fun j => src (ix j)) arg) :
    Fill (fun j => src (ix j)) arg (fun j => n (ix j)) (fun j => g (ix j)) (fun j => ls (ix j)) :=
  ⟨h.toGapTask.change ix prev s,prev.comp (h.list.pull ix),fun j => h.valid (ix j)⟩

theorem Fill.part (h : Fill src x n g ls) :
    Fast src x (fun j => tree ((g j).part (ls j))) := h.data.fst.marked h.list h.space

theorem Fill.slots (h : Fill src x n g ls) {α : Type} {l : ι → List α} {e : ι → α → Data}
    (b : Fast src x (fun j => row (e j) (l j))) :
    Fill (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (e m.1 (item l m)))
      (fun m => n m.1) (fun m => g m.1) (fun m => ls m.1) :=
  h.change (fun m : Slots l => m.1) (Fast.id _ _).fst (b.dslots h.space)

end KMST.RAM
