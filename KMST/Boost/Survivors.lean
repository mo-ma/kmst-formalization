import KMST.Boost.Surplus

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable [f : Funding] {i : Input} {T : Trace} {P Q : Tree} {s : Site} {es : List Edge}
    {xs ys : List Nat} {w : Nat}

/-- Keep every vertex that never belonged to an exhausted component
during a positive interval. Simultaneous events need no tie convention. -/
def liveSet (i : Input) := i.vertices.filter (fun v => !(inactive i).any (fun c => c.side v))

theorem alive_iff :
    w ∈ liveSet i ↔ w ∈ i.vertices ∧ ∀ c ∈ inactive i, c.side w = false := by
  simp [liveSet,List.any_eq_false]

theorem root_alive (i : Input) : i.root ∈ liveSet i := by
  have valid : i.root ∈ i.vertices := List.mem_range.mpr i.validRoot
  refine alive_iff.mpr ⟨valid,fun c hc => ?_⟩
  cases eq : c.side i.root with
  | false => rfl
  | true => exact False.elim ((run_paid hc _ valid eq).1 List.mem_cons_self)

theorem dead (valid : w ∈ i.vertices) (out : w ∉ liveSet i) :
    mass (run i).trace (owner i w) = allowance i w ∧
    ∀ x ∈ (run i).trace, x.1.owner = w → (liveSet i).any x.1.side = false := by
  have gone : ∃ c ∈ inactive i, c.side w = true := by
    apply Classical.byContradiction
    intro no
    exact out (alive_iff.mpr ⟨valid,fun c hc => Bool.eq_false_iff.mpr
      (fun hit => no ⟨c,hc,hit⟩)⟩)
  obtain ⟨c,hc,hit⟩ := gone
  obtain ⟨_,paid,inside⟩ := run_paid hc w valid hit
  refine ⟨paid,fun x hx eq => List.any_eq_false.mpr ?_⟩
  intro v hv yes
  have := inside _ hx eq v yes
  rw [(alive_iff.mp hv).2 _ hc] at this
  contradiction

def emptyOfLive (i : Input) : Growth.Test := fun x =>
  nonroot i x && !(liveSet i).any x.side

theorem unpaid (sub : liveSet i ⊆ xs) :
    debt i xs ≤ mass (run i).trace (emptyOfLive i) := by
  have gone (v : Nat) (hv : v ∈ missingNodes i xs) :=
    dead (missing_iff.mp hv).1 (fun h => (missing_iff.mp hv).2 (sub h))
  have eq : debt i xs = mass (run i).trace (assigned i (missingNodes i xs)) := by
    rw [← paid_sum i _ (missing_nd i xs)]
    exact total_congr (fun v hv => (gone _ hv).1.symm)
  rw [eq]
  apply mass_mono (run_spec i).1.dual.positive
  intro x hx mem
  obtain ⟨nr,hv⟩ := Bool.and_eq_true_iff.mp mem
  have := (gone _ (of_decide_eq_true hv)).2 x hx rfl
  simp [emptyOfLive,nr,this]

def misses (i : Input) (P : Tree) : Growth.Test := fun x =>
  nonroot i x && !P.vertices.any x.side

def newLive (i : Input) (P : Tree) : Growth.Test := fun x =>
  misses i P x && (liveSet i).any x.side

theorem missed (d : Dual i T) (fixed : i.fixed ⊆ P.vertices) :
    mass T (misses i P) ≤ debt i P.vertices := by
  refine Rat.le_trans (b := mass T (assigned i (missingNodes i P.vertices))) ?_ ?_
  · apply mass_mono d.positive
    intro x hx hit
    obtain ⟨nr,no⟩ := Bool.and_eq_true_iff.mp hit
    have away : x.1.owner ∉ P.vertices := by
      intro hv
      have yes : P.vertices.any x.1.side = true := List.any_eq_true.mpr ⟨_,hv,x.1.own⟩
      simp [yes] at no
    exact Bool.and_eq_true_iff.mpr ⟨nr,decide_eq_true (missing_iff.mpr ⟨d.index x hx,away⟩)⟩
  · apply allowance_bound d
    intro v hv
    obtain ⟨mem,out⟩ := missing_iff.mp hv
    exact ⟨mem,fun h => out (fixed h)⟩

end KMST.Boost.Predicted
