import KMSTRAM.Path
import KMSTRAM.Space

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Metric
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {G : ι → Graph}
  {rs : ι → List Nat} {k : ι → Nat} {t : ι → Tree} {f : ι → Rat}

theorem Fast.len {α : Type} {e : α → Data} {l : ι → List α}
    (h : Fast src x (fun i => row e (l i))) (storage : Space src x) :
    Bound src (fun i => (l i).length) := (h.space storage).length

theorem Fast.price (h : Fast src x (fun i => fraction (f i))) (storage : Space src x) :
    Fraction src x f := by
  have s := h.space storage
  unfold fraction signed at s
  have a := s.fst.fst.magnitude
  have b := s.fst.snd.magnitude
  exact ⟨h,(a.width_plus b).smaller (by intro i;omega),s.snd.magnitude⟩

theorem Fast.restore (graphRun : Fast src x (fun i => graph (G i))) (g : GraphSize src G)
    (region : Fast src x (fun i => row Data.atom (rs i)))
    (quota : Fast src x (fun i => .atom (k i))) (cap : Bound src k)
    (candidate : Fast src x (fun i => tree (t i))) (storage : Space src x) :
    Fast src x (fun i => tree (Metric.restore (G i) (rs i) (k i) (t i))) := by
  have len := region.len storage
  have zero := Fast.const src x 0
  have head := candidate.fst.getD zero (candidate.fst.len storage)
    (a := fun _ => 0) zero
  have root := region.getD head len (a := fun _ => 0) zero
  let es i := (t i).edges
  let ix (j : Slots es) := j.1
  have arg := Fast.id (fun j : Slots es => src j.1) (fun j => .pair (x j.1) (edge (item es j)))
  have reg := arg.fst.comp (region.pull ix)
  have fallback := Fast.const (fun j : Slots es => src j.1)
    (fun j => Data.pair (x j.1) (edge (item es j))) 0
  have start := reg.getD arg.snd.fst (len.pull ix) (a := fun _ => 0) fallback
  have stop := reg.getD arg.snd.snd.fst (len.pull ix) (a := fun _ => 0) fallback
  have expand := (arg.fst.comp (graphRun.pull ix)).path (g.pull ix) start stop
  have paths : Fast src x (fun i => row edge (Metric.pool (G i) (rs i) (es i))) :=
    candidate.snd.flatMap (candidate.snd.len storage) edge (fun i => Metric.paths (G i) (rs i))
      ((g.vertices.pull ix).mono (fun _ => (path_valid _ _ _).2)) expand
  exact (paths.extract (paths.len storage) quota cap root).congr
    (by intro i;rw [Metric.restore,List.headD_eq_getD];rfl)

theorem Fast.retained {tol : ι → Rat} (graphRun : Fast src x (fun i => graph (G i)))
    (g : GraphSize src G) (radius : Fraction src x tol)
    (anchors : Fast src x (fun i => row Data.atom (rs i))) (storage : Space src x) :
    Fast src x (fun i => row Data.atom (Metric.retained (G i) (tol i) (rs i))) := by
  let vs (i : ι) := List.range (G i).n
  let ix (j : Slots vs) := j.1
  let as (j : Slots vs) := rs j.1
  let env (j : Slots vs) := Data.pair (x j.1) (.atom (item vs j))
  have vertices := graphRun.fst.range g.vertices
  refine vertices.filter (vertices.len storage)
    (fun i v => (rs i).any fun a => decide (Metric.distance (G i) v a ≤ tol i)) ?_
  have arg := Fast.id (fun j : Slots vs => src j.1) env
  have list := arg.fst.comp (anchors.pull ix)
  let owner (l : Slots as) := l.1.1
  have sub := Fast.id (fun l : Slots as => src l.1.1)
    (fun l => .pair (env l.1) (.atom (item as l)))
  have dist := (sub.fst.fst.comp (graphRun.pull owner)).distance (g.pull owner) sub.fst.snd sub.snd
  have good := Decides.priceLE dist ((radius.pull owner).comp sub.fst.fst)
  have all := Decides.any list ((anchors.len storage).pull ix)
    (fun j a => Metric.distance (G j.1) (item vs j) a ≤ tol j.1) good
  exact all.congr (by intro j;simp [List.any_eq_true,ix,vs])

end KMST.RAM
