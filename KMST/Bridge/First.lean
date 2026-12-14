import KMST.Bridge.Switch

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The executable first sweep now resolves all its size changes.
The only continuation is the prize purchase at a certified high
ordinary lower bound. -/
namespace KMST.First
open Growth Param Search

inductive Sweep where
  | answer (t : Tree)
  | purchase (z x : Rat)

def finish (i : Input) (B : Rat) (k : Nat) : Outcome → Sweep
  | .direct t => .answer t
  | .buy z x => .purchase z x
  | .transition z x y =>
    let u := point i (priceLine B) z
    let l := point i (priceLine B) x
    let r := point i (priceLine B) y
    .answer (orderTree (Bridge.transition u l r k) i.root)

def sweep (i : Input) (B : Rat) (k : Nat) := finish i B k (search i B k)

def SweepSpec (i : Input) (B C : Rat) (k : Nat) : Sweep → Prop
  | .answer t => ∃ m, k ≤ m ∧ Feasible i.G m t ∧ Witness C t.cost
  | .purchase z x => Valid i B C k (.buy z x)

variable {i : Input} {B C : Rat} {k : Nat}

theorem finish_spec (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (short : Short i (rho explicit B)) (g : Guess explicit B C) {o : Outcome}
    (h : Valid i B C k o) : SweepSpec i B C k (finish i B k o) := by
  cases o with
  | direct | buy => exact h
  | transition z x y =>
    obtain ⟨_,_,below,l,r,lo,hi⟩ := h
    obtain ⟨tree,keep,size,cost⟩ := Bridge.transition_spec l r conn valid short lo hi
    obtain ⟨ok,eq,_⟩ := tree.order (keep List.mem_cons_self)
    rw [size] at ok
    refine ⟨k,Nat.le_refl _,ok,.fromRun g (.empty below rfl rfl) cost ?_⟩
    rw [eq,Rat.add_zero];exact Rat.le_refl

theorem sweep_spec (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (cap : k ≤ i.G.n) (short : Short i (rho explicit B)) (g : Guess explicit B C)
    (pos : 0 < C) : SweepSpec i B C k (sweep i B k) :=
  finish_spec conn valid short g (search_valid conn valid cap short g pos)

theorem prepared_sweep {H : Graph} {t : Tree} {r : Nat} {A : List Nat}
    (ready : Metric.Ready H k t (rho explicit B) r A) (pos : 0 < t.cost)
    (g : Guess explicit B t.cost) :
    let i := base H r A (ready.optimal.1.tree.valid _ (ready.fixed List.mem_cons_self))
    SweepSpec i B t.cost k (sweep i B k) := by
  intro i
  have valid : i.fixed ⊆ i.vertices := fun _ h => List.mem_range.mpr
    (ready.optimal.1.tree.valid _ (ready.fixed h))
  exact sweep_spec ready.connected valid ready.capacity ready.short g pos

end KMST.First
