import KMST.Boost.Paths

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {X : List Nat} {a b c : Nat → Nat} {u v w : Nat}
    {S R : State} {i : Input}

variable [f : Funding] {p : Nat} {P : Tree} {ev : Alarm} {t : Tree}

def points (i : Input) (a : Nat → Nat) := (liveSet i).map a

theorem empowered (hp : current i S ev ∈ (run i).phases) (dt : 0 < ev.time)
    (live : w ∈ liveSet i) : ∃ v ∈ leaders i S, S.color v = S.color w := by
  obtain ⟨valid,awake⟩ := alive_iff.mp live
  apply Classical.byContradiction
  intro no
  let ph := current i S ev
  have idle : ph.idle w = true := idle_iff.mpr ⟨dt,fun v hv eq => no ⟨v,hv,eq⟩⟩
  have mem : ph.group w ∈ inactive i := List.mem_flatMap.mpr
    ⟨ph,hp,List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨valid,idle⟩,rfl⟩⟩
  have gone := awake _ mem
  rw [show (ph.group w).side w = true from (ph.group w).own] at gone
  contradiction

theorem accounts (hp : current i S ev ∈ (run i).phases) (dt : 0 < ev.time)
    (compat : Compatible P.vertices S.color a) (root : i.root ∈ P.vertices)
    (active : u ∈ leaders i S) (bill : reserved i (points i a) (site S u) = true) :
    ∃ v ∈ leaders i S, newLive i P (site S v) = true ∧
      (leader i S (S.color (a v))).getD 0 = u := by
  obtain ⟨none,hit⟩ := Bool.and_eq_true_iff.mp bill
  obtain ⟨x,hx,yes⟩ := List.any_eq_true.mp hit
  obtain ⟨w,live,rfl⟩ := List.mem_map.mp hx
  have same : S.color (a w) = S.color u := eq_of_beq yes
  have away : ¬marked P.vertices S.color w := by
    intro marked
    have eq := (compat.inPlace _ marked).2.symm.trans same
    have meets : (liveSet i).any (site S u).side = true :=
      List.any_eq_true.mpr ⟨w,live,beq_iff_eq.mpr eq⟩
    simp [emptyOfLive,meets] at none
  obtain ⟨v,hv,eq⟩ := empowered hp dt live
  have label : a w = a v := compat.unified _ _ away eq.symm
  have miss : P.vertices.any (site S v).side = false := by
    apply List.any_eq_false.mpr
    intro z hz hit
    exact away ⟨z,hz,(eq_of_beq hit).trans eq⟩
  have no : (site S v).side i.root = false := Bool.eq_false_iff.mpr (List.any_eq_false.mp miss _ root)
  have surv : (liveSet i).any (site S v).side = true :=
    List.any_eq_true.mpr ⟨_,live,beq_iff_eq.mpr eq.symm⟩
  have lead : leader i S (S.color u) = some u := eq_of_beq (List.mem_filter.mp active).2
  exact ⟨v,hv,by simp [newLive,misses,miss,nonroot,no,surv],by rw [← label,same,lead];rfl⟩

theorem inject_rate (hp : current i S ev ∈ (run i).phases) (dt : 0 < ev.time)
    (compat : Compatible P.vertices S.color a) (root : i.root ∈ P.vertices) :
    rate (batch i S) (reserved i (points i a)) ≤ rate (batch i S) (newLive i P) := by
  let old := (leaders i S).filter (reserved i (points i a) ∘ site S)
  let pay := (leaders i S).filter (newLive i P ∘ site S)
  let dest v := (leader i S (S.color (a v))).getD 0
  have nd : old.Nodup := List.nodup_range.sublist
    (List.filter_sublist.trans List.filter_sublist)
  have sub : old ⊆ pay.map dest := by
    intro u hu
    obtain ⟨act,hit⟩ := List.mem_filter.mp hu
    obtain ⟨v,hv,paid,eq⟩ := accounts hp dt compat root act hit
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,paid⟩,eq⟩
  have len := length_subset nd sub
  rw [List.length_map] at len
  rw [show rate = fun (ss : List Site) p => (ss.countP p : Rat) from
    funext (fun ss => funext (fun p => total_bit p ss))]
  simp only [batch,List.countP_eq_length_filter,List.filter_map,List.length_map]
  exact Rat.natCast_le_natCast.mpr len

end KMST.Boost.Predicted
