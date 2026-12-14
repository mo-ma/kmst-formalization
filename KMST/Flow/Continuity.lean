import KMST.Flow.Realize

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Continuity at a common limiting price. The histories can have
different phase counts, orders of tied events and pruned trees. Their
mass agrees for every test on sites. -/
namespace KMST.Param
open Growth Search Flow

variable {i : Input} {p : Form} {h : History} {x y z : Rat} {k : Nat}

def Final (i : Input) (h : History) :=
  ∀ v < i.G.n, h.color v = h.color i.root

theorem completed (valid : Along x z (Legal i p h)) (final : Final i h) :
    Finished (point i p z) (realize h.trace z) := by
  intro S closed v hv
  exact closure_at (closed_legal valid).2.1 closed v _ (final v (List.mem_range.mp hv))

theorem limiting_path (n : Nat) (prev : Along x z (Legal i p h))
    (valid : weak (rows x (follow i p x n h).tests) z)
    (final : Final i (follow i p x n h).out) :
    ∃ m ≤ n, Flow.Path (point i p z) m (realize h.trace z)
      (realize (follow i p x n h).out.trace z) := by
  induction n generalizing h with
  | zero => exact ⟨0,Nat.le_refl _,.done (completed prev final)⟩
  | succ n ih =>
    rw [follow] at valid final ⊢
    cases eq : winner i p x h with
    | none =>
      rw [eq] at final
      exact ⟨0,Nat.zero_le _,.done (completed prev final)⟩
    | some a =>
      rw [eq] at valid final
      simp only [rows,List.flatMap_append,weak,List.forall_mem_append] at valid
      have localRows : weak (rows x (checks i p x h)) z := valid.1
      have b := block prev localRows eq
      obtain ⟨m,small,path⟩ := ih (next_legal prev localRows eq).1 valid.2 final
      refine ⟨m+1,Nat.succ_le_succ small,.step b ?_ path⟩
      rw [trace_step]
      exact Equal.refl _

theorem Limiting.path (lim : Limiting i p x z) (conn : Connected i.G) :
    ∃ m ≤ 2*i.G.n, Flow.Path (point i p z) m [] (limitTrace i p x z) := by
  obtain ⟨hx,hz,rowsOk⟩ := lim
  have init : Along x z (Legal i p start) := by
    intro t lo hi
    exact ⟨prices_between hx hz lo hi,inv_start _,by intro _ hem;contradiction⟩
  have all : Final i (record i p x).out := by
    intro v hv
    change ((record i p x).out.eval x).color v = ((record i p x).out.eval x).color i.root
    rw [at_sample i hx]
    exact joined (i := point i p x) conn (run_spec _).2.1 v hv
  exact limiting_path _ init rowsOk all

theorem Limiting.self (i : Input) (hx : 0 ≤ p.eval x) : Limiting i p x x :=
  ⟨hx,hx,constraints _ _⟩

theorem continuity (conn : Connected i.G) (left : Limiting i p x z)
    (right : Limiting i p y z) :
    Flow.Equal (limitTrace i p x z) (limitTrace i p y z) := by
  obtain ⟨_,_,lhs⟩ := left.path conn
  obtain ⟨_,_,rhs⟩ := right.path conn
  exact lhs.unique rhs (Equal.refl _)

theorem limit_value_eq (conn : Connected i.G) (left : Limiting i p x z)
    (right : Limiting i p y z) (k : Nat) :
    limitValue i p k x z = limitValue i p k y z := by
  have e := continuity conn left right (nonroot i)
  rw [value_eq,value_eq,e]

theorem limit_ordinary (conn : Connected i.G) (lim : Limiting i p x z) (k : Nat) :
    limitValue i p k x z = First.value (point i p z) k :=
  (limit_value_eq conn lim (Limiting.self _ lim.2.1) k).trans (sample_value i k lim.2.1)

theorem limit_mass (conn : Connected i.G) (lim : Limiting i p x z) (q : Test) :
    mass (limitTrace i p x z) q = mass (run (point i p z)).trace q := by
  rw [← at_sample i lim.2.1]
  exact continuity conn lim (Limiting.self _ lim.2.1) q

end KMST.Param

namespace KMST.First
open Param Search Growth

variable {i : Input} {B C z : Rat} {k : Nat} {r : Search.Result}

theorem Located.decision (loc : Located i B k r z) (conn : Connected i.G) :
    let j := point i (priceLine B) z
    value j k ≤ threshold explicit B ∧
    (k ≤ size (point i (priceLine B) r.hi) ∨ value j k = threshold explicit B) := by
  have below := loc.below
  have right := loc.other
  rw [limit_ordinary conn loc.low] at below
  rw [limit_ordinary conn loc.high] at right
  exact ⟨below,right.imp_right (Rat.le_antisymm below)⟩

/-- Exact output of the price search prior to tree interpolation. The
two non-direct cases have all the data needed to start a purchase
or interpolate between the limiting trees. -/
inductive Outcome where
  | buy (x : Rat) (lowSample : Rat)
  | direct (t : Tree)
  | transition (x left right : Rat)

def search (i : Input) (B : Rat) (k : Nat) : Outcome :=
  match first i B k (digitsFor i B) with
  | .purchase => .buy 0 0
  | .answer t => .direct t
  | .bracket bracket =>
    let z := (resolve i B k bracket).1
    if k ≤ size (point i (priceLine B) bracket.hi)
    then .transition z bracket.lo bracket.hi
    else .buy z bracket.lo

def Valid (i : Input) (B C : Rat) (k : Nat) : Outcome → Prop
  | .buy z x =>
    0 ≤ z ∧ z ≤ 1 ∧ threshold explicit B ≤ value (point i (priceLine B) z) k ∧
    (z = 0 ∨ (value (point i (priceLine B) z) k = threshold explicit B ∧
      Limiting i (priceLine B) x z ∧ size (point i (priceLine B) x) < k))
  | .direct t => ∃ m, k ≤ m ∧ Feasible i.G m t ∧ Witness C t.cost
  | .transition z x y =>
    0 ≤ z ∧ z ≤ 1 ∧ value (point i (priceLine B) z) k ≤ threshold explicit B ∧
    Limiting i (priceLine B) x z ∧ Limiting i (priceLine B) y z ∧
    size (point i (priceLine B) x) < k ∧ k ≤ size (point i (priceLine B) y)

theorem search_valid (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (cap : k ≤ i.G.n) (short : Short i (rho explicit B)) (g : Guess explicit B C)
    (pos : 0 < C) : Valid i B C k (search i B k) := by
  have spec := first_spec conn valid cap short g pos (digitsFor i B)
  unfold search
  cases eq : first i B k (digitsFor i B) with
  | purchase =>
    rw [eq,Correct] at spec
    refine ⟨Rat.le_refl,by decide,?_,Or.inl rfl⟩
    rw [point_eq,Rat.zero_mul]
    exact spec
  | answer t => rw [eq] at spec;exact spec
  | bracket r =>
    rw [eq,Correct] at spec
    have loc := (resolve_spec g spec.1).1
    obtain ⟨below,other⟩ := loc.decision conn
    have lo := Rat.le_trans spec.1.left loc.left
    have hi := Rat.le_trans loc.right spec.1.right
    dsimp only
    split
    · next large => exact ⟨lo,hi,below,loc.low,loc.high,loc.small,large⟩
    · next small =>
      have same := other.resolve_left small
      exact ⟨lo,hi,by rw [same];exact Rat.le_refl,Or.inr ⟨same,loc.low,loc.small⟩⟩

theorem prepared_search {H : Graph} {t : Tree} {r : Nat} {A : List Nat}
    (ready : Metric.Ready H k t (rho explicit B) r A) (pos : 0 < t.cost)
    (g : Guess explicit B t.cost) :
    let i := base H r A (ready.optimal.1.tree.valid _ (ready.fixed List.mem_cons_self))
    Valid i B t.cost k (search i B k) := by
  intro i
  have valid : i.fixed ⊆ i.vertices := fun _ h => List.mem_range.mpr
    (ready.optimal.1.tree.valid _ (ready.fixed h))
  exact search_valid ready.connected valid ready.capacity ready.short g pos

end KMST.First
