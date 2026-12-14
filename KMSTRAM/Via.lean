import KMSTRAM.GraphSize
import KMSTRAM.Option

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Metric
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {G : ι → Graph}
  {u v n : ι → Nat} {ts : ι → Table} {e : ι → Edge}

theorem table_len (G : Graph) (v n : Nat) : (table G v n).length = G.n := by
  cases n <;> simp [table,tabulate]

theorem Fast.direct (l : Fast src x (fun i => .atom (u i)))
    (r : Fast src x (fun i => .atom (v i))) :
    Fast src x (fun i => optionPath (Metric.direct (u i) (v i))) := by
  refine ((Decides.eq l r).branch (Fast.fixed _ _ (optionPath (Option.some [])))
    (Fast.fixed _ _ (optionPath none))).congr ?_
  intro i
  unfold Metric.direct
  split <;> rfl

theorem Fast.lookup (h : Fast src x (fun i => tableData (ts i)))
    (len : Bound src (fun i => (ts i).length))
    (idx : Fast src x (fun i => .atom (u i))) :
    Fast src x (fun i => optionPath (Metric.lookup (ts i) (u i))) :=
  h.getD idx len (a := fun _ => none) (Fast.fixed _ _ _)

theorem Fast.via (h : Fast src x (fun i => tableData (ts i)))
    (len : Bound src (fun i => (ts i).length))
    (start : Fast src x (fun i => .atom (u i)))
    (ed : Fast src x (fun i => edge (e i)))
    (cap : Bound src n)
    (valid : ∀ i p, Metric.lookup (ts i) (e i).v = Option.some p → p.length ≤ n i) :
    Fast src x (fun i => optionPath (Metric.via (ts i) (u i) (e i))) := by
  let val i := Metric.lookup (ts i) (e i).v
  have prev := h.lookup len ed.snd.fst
  have append := prev.optMap pathData (fun i l => e i :: l) (by
    let ix (j : Present val) := j.val
    have arg := Fast.id (fun j : Present val => src j.val)
      (fun j => .pair (x j.val) (pathData (payloadOf val j)))
    exact Fast.cons (a := fun j : Present val => e j.val)
      (arg.fst.comp (ed.pull ix)) arg.snd
      ((cap.pull ix).mono (fun j => valid _ _ (payload_eq val j))))
  refine ((Decides.eq ed.fst start).branch append (Fast.fixed _ _ (optionPath none))).congr ?_
  intro i
  unfold Metric.via
  split <;> rfl

theorem candidate_len (G : Graph) (v : Nat) (t : Table) (u : Nat) :
    (candidates G v t u).length ≤ 1+G.oriented.length := by
  rw [candidates,List.length_append]
  exact Nat.add_le_add (by cases Metric.direct u v <;> simp) (List.length_filterMap_le _ _)

theorem Fast.relax (graphRun : Fast src x (fun i => graph (G i))) (g : GraphSize src G)
    (target : Fast src x (fun i => .atom (v i))) (start : Fast src x (fun i => .atom (u i)))
    (h : Fast src x (fun i => tableData (table (G i) (v i) (n i))))
    (cap : Bound src n) :
    Fast src x (fun i => optionPath (best (candidates (G i) (v i)
      (table (G i) (v i) (n i)) (u i)))) := by
  let es (i : ι) := (G i).oriented
  let tabs (i : ι) := table (G i) (v i) (n i)
  have len : Bound src (fun i => (tabs i).length) :=
    g.vertices.mono (by simp [tabs,table_len])
  have first := (start.direct target).optList
  have extra := (graphRun.oriented g.edges).filterMap g.oriented pathData
    (fun i => Metric.via (tabs i) (u i)) (by
      let ix (j : Slots es) := j.1
      have arg := Fast.id (fun j : Slots es => src j.1)
        (fun j => .pair (x j.1) (edge (item es j)))
      refine (arg.fst.comp (h.pull ix)).via (len.pull ix)
        (arg.fst.comp (start.pull ix)) arg.snd (cap.pull ix) ?_
      intro j p hp
      exact ((table_spec _ _ _).1 _ (Graph.oriented_bounds (item_mem es j)).2 _ hp).2)
  have a : Bound src (fun i => (Metric.direct (u i) (v i)).toList.length) := by
    refine (Bound.const _ 1).mono ?_
    intro i
    cases Metric.direct (u i) (v i) <;> simp
  have b := g.oriented.mono (v := fun i => ((es i).filterMap (Metric.via (tabs i) (u i))).length)
    (fun _ => List.length_filterMap_le _ _)
  have all := first.append a extra b
  refine all.bestPath ((a.add b).mono (by simp [es,tabs])) g (cap.add (Bound.const _ 1)) ?_
  intro i p hp
  obtain ⟨walk,size⟩ := candidate_sound (G := G i) (v := v i) (u := u i)
    (table_spec _ _ (n i)).1 hp
  exact ⟨walk.input,size⟩

end KMST.RAM
