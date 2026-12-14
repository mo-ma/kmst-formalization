import KMSTRAM.Pool

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Metric
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {es : ι → List Edge} {seen : ι → List Nat} {e : ι → Edge}
  {t : ι → Tree} {k r : ι → Nat}

theorem Fast.flip (h : Fast src x (fun i => edge (e i))) :
    Fast src x (fun i => edge (e i).flip) := h.snd.fst.pair (h.fst.pair h.snd.snd)

theorem Fast.orient (h : Fast src x (fun i => edge (e i)))
    (cur : Fast src x (fun i => row Data.atom (seen i)))
    (cap : Bound src (fun i => (seen i).length)) :
    Fast src x (fun i => edge (Metric.orient (seen i) (e i))) := by
  refine ((Decides.mem h.fst cur cap).branch h h.flip).congr ?_
  intro i
  unfold Metric.orient
  split <;> rfl

theorem Fast.findCut (list : Fast src x (fun i => row edge (es i)))
    (len : Bound src (fun i => (es i).length))
    (cur : Fast src x (fun i => row Data.atom (seen i)))
    (cap : Bound src (fun i => (seen i).length)) :
    Fast src x (fun i => optional edge ((es i).find? (crosses (seen i)))) := by
  refine list.find len (fun i => crosses (seen i)) ?_
  let ix (j : Slots es) := j.1
  have arg := Fast.id (fun j : Slots es => src j.1) (fun j => .pair (x j.1) (edge (item es j)))
  have prev := arg.fst.comp (cur.pull ix)
  have l := Decides.mem arg.snd.fst prev (cap.pull ix)
  have r := Decides.mem arg.snd.snd.fst prev (cap.pull ix)
  refine ((l.and r.neg).or (l.neg.and r)).congr ?_
  intro j
  dsimp only [ix,crosses]
  by_cases h : (item es j).u ∈ seen j.1 <;> simp [h]

theorem Fast.takeOne (list : Fast src x (fun i => row edge (es i)))
    (len : Bound src (fun i => (es i).length))
    (cur : Fast src x (fun i => tree (t i)))
    (vs : Bound src (fun i => (t i).vertices.length))
    (cs : Bound src (fun i => (t i).edges.length)) :
    Fast src x (fun i => tree (RAM.takeOne (es i) (t i))) := by
  let found (i : ι) := (es i).find? (crosses (t i).vertices)
  have opt := list.findCut len cur.fst vs
  refine opt.isSome.casesOn ?_ ?_
  · let ix (j : {i // (found i).isSome}) := j.val
    let b (j : {i // (found i).isSome}) := (found j.val).get j.property
    let a (j : {i // (found i).isSome}) := Metric.orient (t j.val).vertices (b j)
    have ed := ((opt.pull ix).get (fun j => j.property)).orient (cur.fst.pull ix) (vs.pull ix)
    have v := Fast.cons (a := fun j => (a j).v) ed.snd.fst (cur.fst.pull ix) (vs.pull ix)
    have u := Fast.cons (a := a) ed (cur.snd.pull ix) (cs.pull ix)
    refine (v.pair u).congr ?_
    intro j
    have eq : (es j.val).find? (crosses (t j.val).vertices) = Option.some (b j) :=
      (Option.some_get j.property).symm
    conv => rhs;rw [RAM.takeOne,eq]
    rfl
  · let ix (j : {i // ¬ (found i).isSome}) := j.val
    refine (cur.pull ix).congr ?_
    intro j
    have eq : (es j.val).find? (crosses (t j.val).vertices) = none :=
      Option.not_isSome_iff_eq_none.mp j.property
    rw [RAM.takeOne,eq]

theorem Fast.extract (list : Fast src x (fun i => row edge (es i)))
    (len : Bound src (fun i => (es i).length))
    (quota : Fast src x (fun i => .atom (k i))) (cap : Bound src k)
    (root : Fast src x (fun i => .atom (r i))) :
    Fast src x (fun i => tree (Metric.extract (k i) (r i) (es i))) := by
  let n i := k i - 1
  let s i := build (es i) ⟨[r i],[]⟩
  have bound : Bound src n := cap.mono (fun _ => Nat.sub_le _ _)
  have count := quota.sub (Fast.const _ _ 1) cap
  have head := Fast.cons (a := r) root (Fast.nil _ _ Data.atom) (Bound.const _ 0)
  have iter := count.iterate bound tree s (head.pair (Fast.nil _ _ edge)) (by
    let ix (j : Steps n) := j.1
    let cur (j : Steps n) := s j.1 j.2.val
    have arg := Fast.id (fun j : Steps n => src j.1)
      (fun j => Data.pair (x j.1) (tree (cur j)))
    have vs : Bound (fun j : Steps n => src j.1) (fun j => (cur j).vertices.length) :=
      (bound.pull ix).mono (fun j => Nat.le_trans (build_length _ _ _).1 j.2.isLt)
    have cs : Bound (fun j : Steps n => src j.1) (fun j => (cur j).edges.length) :=
      (bound.pull ix).mono (fun j => Nat.le_trans (build_length _ _ _).2 (Nat.le_of_lt j.2.isLt))
    exact (arg.fst.comp (list.pull ix)).takeOne (len.pull ix) arg.snd vs cs)
  exact iter.congr (fun _ => congrArg tree (extract_eq _ _ _).symm)

end KMST.RAM
