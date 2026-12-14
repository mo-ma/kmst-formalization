import KMSTRAM.ScaleRun

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {G H : ι → Graph} {M : Nat} {us vs : ι → List Nat} {v r : ι → Nat}
  {a : ι → Tree} {es : ι → List Edge} {q : ι → KMST.Test.Scale}
  {E : ι → PrizeFlow.Set} {c : ι → PrizeFlow.Connection} {l : ι → PrizeFlow.Labels}

def groupData (E : PrizeFlow.Set) := Data.pair (.atom E.seed) (row Data.atom E.rest)
def connection (c : PrizeFlow.Connection) := Data.pair (groupData c.ends) (tree c.path)

theorem Decides.nodup (list : Fast src x (fun j => row Data.atom (us j)))
    (s : Space src x) : Decides src x (fun j => (us j).Nodup) := by
  have cap := list.len s
  let env (m : Slots us) := Data.pair (x m.1) (.pair (row Data.atom (item us m :: after us m))
    (flag (after us m).Nodup))
  have arg := Fast.id (fun m : Slots us => src m.1) env
  have len : Bound (fun m : Slots us => src m.1) (fun m => (after us m).length) :=
    (cap.pull (fun m : Slots us => m.1)).mono (by intro m;simp [after])
  have ih : Decides (fun m : Slots us => src m.1) env (fun m => (after us m).Nodup) := arg.snd.snd
  refine list.suffix cap (fun _ l => flag l.Nodup) (Fast.fixed _ _ _) ?_
  exact ((Decides.mem arg.snd.fst.uncons.fst arg.snd.fst.uncons.snd len).neg.and ih).congr
    (by intro m;rw [List.nodup_cons])

theorem Fast.groupNodes (data : Fast src x (fun j => groupData (E j))) (s : Space src x) :
    Fast src x (fun j => row Data.atom (E j).nodes) :=
  data.fst.cons data.snd (data.snd.len s)

namespace ScaleRun
variable (h : ScaleRun src x G q M)
include h

theorem groups :
    Fast src x (fun j => row groupData (Test.groups (q j) (G j))) := by
  let vs j := List.range (G j).n
  let ws (u : Slots vs) := Test.words (vs u.1) (min (G u.1).n (q u.1).cap)
  have sub := h.each h.vertices
  refine h.vertices.dflatMap h.space (fun _ => groupData) (fun j v =>
    (Test.words (vs j) (min (G j).n (q j).cap)).map (PrizeFlow.Set.mk v)) ?_
  have arg := Fast.id (fun m : Slots ws => src m.1.1)
    (fun m => .pair (.pair (x m.1.1) (.atom (item vs m.1))) (row Data.atom (item ws m)))
  exact sub.choices.map (sub.choices.len sub.space) groupData
    (fun u => PrizeFlow.Set.mk (item vs u)) (arg.fst.snd.pair arg.snd)

theorem admissible (data : Fast src x (fun j => groupData (E j)))
    (valid : ∀ j, (E j).nodes ⊆ List.range (G j).n) :
    Decides src x (fun j => Test.admissible (q j) (E j)) := by
  let rest j := (E j).rest
  have hr (j) := List.mem_range.mp (List.cons_subset.mp (valid j)).1
  have sub (j) := (List.cons_subset.mp (valid j)).2
  have hd := h.listed data.fst hr
  have live := h.allowed data.snd sub
  have ne : Decides src x (fun j => rest j ≠ []) :=
    (Decides.eq data.snd.length (Fast.const _ _ 0)).neg.congr (by simp [rest])
  have small : Decides src x (fun j => ∀ u ∈ rest j, (q j).h u ≤ (q j).h (E j).seed) := by
    have a := h.each data.snd
    have arg := Fast.id (fun m : Slots rest => src m.1)
      (fun m => .pair (x m.1) (.atom (item rest m)))
    refine Decides.dall data.snd h.space (fun j u => (q j).h u ≤ (q j).h (E j).seed) ?_
    exact Decides.priceLE (a.value arg.snd (fun m => List.mem_range.mp (sub m.1 (item_mem rest m))))
      (a.value (arg.fst.comp (data.fst.pull (fun m : Slots rest => m.1))) (fun m => hr m.1))
  exact (Decides.nodup (data.groupNodes h.space) h.space).and
    (ne.and (live.and ((Decides.eq data.fst h.root).or (hd.and small))))

end ScaleRun
end KMST.RAM
