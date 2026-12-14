import KMSTRAM.Suffix
import KMSTRAM.Format

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {es : ι → List Edge} {d : ι → Nat} {t : ι → Tree}

theorem sum_size (len : Bound src (fun i => (es i).length))
    (cap : Bound src d)
    (small : ∀ i, ∀ e ∈ es i, Bit.Small (d i) e.weight) :
    Precision src (fun i => total Edge.weight (es i)) :=
  Precision.of_small ((cap.add (Bound.const _ 1)).mul len)
    (fun i => Bit.Small.sum (small i))

theorem Fast.totalCost (h : Fast src x (fun i => row edge (es i)))
    (len : Bound src (fun i => (es i).length)) (cap : Bound src d)
    (small : ∀ i, ∀ e ∈ es i, Bit.Small (d i) e.weight) :
    Fraction src x (fun i => total Edge.weight (es i)) := by
  refine ⟨h.suffix len (fun _ l => fraction (total Edge.weight l))
    (Fast.fixed _ _ (fraction 0)) ?_,sum_size len cap small⟩
  let ix (j : Slots es) := j.1
  let raw (j : Slots es) := src j.1
  let env (j : Slots es) := Data.pair (x j.1)
    (.pair (row edge (item es j :: after es j)) (fraction (total Edge.weight (after es j))))
  have arg := Fast.id raw env
  have head := arg.snd.fst.uncons.fst
  unfold edge at head
  have u : Fraction raw env (fun j => (item es j).weight) :=
    ⟨head.snd.snd,Precision.of_small (cap.pull ix) (fun j => small _ _ (item_mem es j))⟩
  have v : Fraction raw env (fun j => total Edge.weight (after es j)) :=
    ⟨arg.snd.snd,sum_size len.after (cap.pull ix)
      (fun j e he => small _ e (after_sub es j he))⟩
  exact (u.add v).run

theorem Fast.cost {inst : ι → Instance}
    (h : Fast (fun i => (inst i).input) x (fun i => tree (t i)))
    (valid : ∀ i, Feasible (inst i).G (inst i).k (t i)) :
    Fraction (fun i => (inst i).input) x (fun i => (t i).cost) := by
  have len : Bound (fun i => (inst i).input) (fun i => (t i).edges.length) := by
    refine (Instance.nBound.pull inst).mono ?_
    intro i
    have := (valid i).tree.count
    have := (valid i).quota
    have := (inst i).cap
    omega
  unfold tree at h
  exact h.snd.totalCost len (Bound.input _) (fun i e he =>
    Bit.edge (inst i).k ((valid i).tree.in_graph he))

end KMST.RAM
