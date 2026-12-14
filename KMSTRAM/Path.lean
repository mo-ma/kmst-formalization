import KMSTRAM.Via

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Metric
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {G : ι → Graph}
  {u v n : ι → Nat}

theorem Fast.table (graphRun : Fast src x (fun i => graph (G i))) (g : GraphSize src G)
    (target : Fast src x (fun i => .atom (v i)))
    (count : Fast src x (fun i => .atom (n i))) (cap : Bound src n) :
    Fast src x (fun i => tableData (Metric.table (G i) (v i) (n i))) := by
  let vertices (i : ι) := List.range (G i).n
  have len : Bound src (fun i => (vertices i).length) := g.vertices.mono (by simp [vertices])
  have list := graphRun.fst.range g.vertices
  let s (i : ι) := Metric.table (G i) (v i)
  refine count.iterate cap tableData s ?_ ?_
  · refine list.map len optionPath (fun i j => Metric.direct j (v i)) ?_
    have env := Fast.id (fun j : Slots vertices => src j.1)
      (fun j => .pair (x j.1) (.atom (item vertices j)))
    exact env.snd.direct (env.fst.comp (target.pull (fun j : Slots vertices => j.1)))
  let ix (j : Steps n) := j.1
  let vs (j : Steps n) := vertices j.1
  let env (j : Steps n) := Data.pair (x j.1) (tableData (s j.1 j.2.val))
  have arg := Fast.id (fun j : Steps n => src j.1) env
  have prev := arg.fst.comp (list.pull ix)
  refine prev.map (len.pull ix) optionPath (fun j a =>
    best (candidates (G j.1) (v j.1) (s j.1 j.2.val) a)) ?_
  let owner (m : Slots vs) := m.1.1
  have sub := Fast.id (fun m : Slots vs => src m.1.1)
    (fun m => .pair (env m.1) (.atom (item vs m)))
  have stepCap : Bound (fun m : Slots vs => src m.1.1) (fun m => m.1.2.val) :=
    (cap.pull owner).mono (fun m => Nat.le_of_lt m.1.2.isLt)
  exact (sub.fst.fst.comp (graphRun.pull owner)).relax (g.pull owner)
    (sub.fst.fst.comp (target.pull owner)) sub.snd sub.fst.snd stepCap

theorem Fast.path (graphRun : Fast src x (fun i => graph (G i))) (g : GraphSize src G)
    (start : Fast src x (fun i => .atom (u i))) (target : Fast src x (fun i => .atom (v i))) :
    Fast src x (fun i => pathData (Metric.path (G i) (u i) (v i))) := by
  have count := graphRun.fst.sub (Fast.const _ _ 1) g.vertices
  have tabs := graphRun.table g target count (g.vertices.mono (fun _ => Nat.sub_le _ _))
  have r := tabs.lookup (g.vertices.mono (by simp [table_len])) start
  exact r.defaultVal (a := fun _ => []) (Fast.nil _ _ edge)

theorem path_valid (G : Graph) (u v : Nat) :
    path G u v ⊆ G.oriented ∧ (path G u v).length ≤ G.n := by
  unfold path
  by_cases h : u < G.n
  · cases eq : lookup (table G v (G.n-1)) u with
    | none => simp
    | some p =>
      obtain ⟨walk,len⟩ := (table_spec G v _).1 u h _ eq
      exact ⟨walk.input,Nat.le_trans len (Nat.sub_le _ _)⟩
  have le : (table G v (G.n-1)).length ≤ u := by rw [table_len];omega
  rw [lookup,List.getD_eq_getElem?_getD,List.getElem?_eq_none le]
  simp

theorem Fast.distance (graphRun : Fast src x (fun i => graph (G i))) (g : GraphSize src G)
    (start : Fast src x (fun i => .atom (u i))) (target : Fast src x (fun i => .atom (v i))) :
    Fraction src x (fun i => Metric.distance (G i) (u i) (v i)) :=
  g.sum (p := fun i => Metric.path (G i) (u i) (v i)) (fun _ => (path_valid _ _ _).1)
    (g.vertices.mono (fun _ => (path_valid _ _ _).2)) (graphRun.path g start target)

end KMST.RAM
