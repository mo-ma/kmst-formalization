import KMST.Param.Locate

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Local conditions for a limiting interval. An edge is open here if
the sum of endpoint heights has reached its length. Inside a positive
phase each active component must be an entire open-edge component. -/
namespace KMST.Flow
open Growth

def Equal (t u : Trace) := ∀ q : Test, mass t q = mass u q

def Available (i : Input) (t : Trace) (v : Nat) :=
  v ∈ i.fixed ∨ mass t (owner i v) < i.price

def heightSum (t : Trace) (e : Edge) := height t e.u + height t e.v

def Closed (i : Input) (t : Trace) (S : Nat → Bool) :=
  ∀ e ∈ i.G.edges, e.weight ≤ heightSum t e → S e.u = S e.v

def Finished (i : Input) (t : Trace) :=
  ∀ S : Nat → Bool, Closed i t S → ∀ v ∈ i.vertices, S v = S i.root

def FirstIn (i : Input) (t : Trace) (c : Site) :=
  ∃ l r, priority i = l ++ c.owner :: r ∧
    ∀ v ∈ l, c.side v = true → ¬Available i t v

structure Block (i : Input) (t : Trace) (ss : List Site) (d : Rat) : Prop where
  nonneg : 0 ≤ d
  distinct : ss.Nodup
  proper : ∃ c ∈ ss, ∃ v ∈ i.vertices, c.side v = false
  index : ∀ c ∈ ss, c.owner ∈ i.vertices
  cover : ∀ v ∈ i.vertices, Available i t v → ∃ c ∈ ss, c.side v = true
  first : ∀ c ∈ ss, FirstIn i t c
  pays : ∀ c ∈ ss, c.owner ∉ i.fixed →
    0 < rate ss (owner i c.owner) ∧ mass (extend t ss d) (owner i c.owner) ≤ i.price
  joined : ∀ c ∈ ss, ∀ S, Closed i t S → ∀ v, c.side v = true → S v = S c.owner
  safe : ∀ c ∈ ss, ∀ e ∈ i.G.edges, c.side e.u ≠ c.side e.v →
    0 < rate ss (contains e.u) + rate ss (contains e.v) ∧
      heightSum (extend t ss d) e ≤ e.weight

variable {i : Input} {t u w : Trace} {ss zs : List Site} {d a : Rat} {c : Site}

theorem Equal.refl (t : Trace) : Equal t t := fun _ => rfl
theorem Equal.symm (h : Equal t u) : Equal u t := fun p => (h p).symm
theorem Equal.trans (h : Equal t u) (j : Equal u w) : Equal t w :=
  fun p => (h p).trans (j p)
theorem Equal.available (h : Equal t u) (i : Input) (v : Nat) :
    Available i t v ↔ Available i u v := by rw [Available,Available,h _]
theorem Equal.closed (h : Equal t u) (i : Input) (S : Nat → Bool) :
    Closed i t S ↔ Closed i u S := by simp only [Closed,heightSum,height,h _]
theorem Equal.finished (h : Equal t u) (i : Input) : Finished i t ↔ Finished i u := by
  simp only [Finished,h.closed]

theorem Equal.advance (h : Equal t u) (perm : ss.Perm zs) (a : Rat) :
    Equal (extend t ss a) (extend u zs a) := by
  intro q
  have r : rate ss q = rate zs q := total_perm _ perm
  rw [mass_extend,mass_extend,h q,r]

theorem empty_step (t : Trace) (ss : List Site) : Equal t (extend t ss 0) := by
  intro p;rw [mass_extend,Rat.zero_mul,Rat.add_zero]

theorem split_step (t : Trace) (ss : List Site) (a d : Rat) :
    Equal (extend (extend t ss a) ss (d-a)) (extend t ss d) := by
  intro p
  rw [mass_extend,mass_extend,mass_extend];grind

theorem mass_grows (t : Trace) (ss : List Site) (pos : 0 ≤ a) (q : Test) :
    mass t q ≤ mass (extend t ss a) q := by
  have := Rat.mul_nonneg pos (rate_nonneg ss q)
  rw [mass_extend];grind

theorem available_before (t : Trace) (ss : List Site) (pos : 0 ≤ a) {v : Nat}
    (yes : Available i (extend t ss a) v) : Available i t v := by
  have := mass_grows t ss pos (owner i v)
  unfold Available at *;grind

theorem closed_before (t : Trace) (ss : List Site) (pos : 0 ≤ a) {S : Nat → Bool}
    (closed : Closed i (extend t ss a) S) : Closed i t S := by
  intro e he openEdge
  apply closed _ he
  have := mass_grows t ss pos (contains e.u)
  have := mass_grows t ss pos (contains e.v)
  unfold heightSum height at *;grind

theorem Finished.later (fin : Finished i t) (ss : List Site) (pos : 0 ≤ a) :
    Finished i (extend t ss a) := fun S closed => fin S (closed_before _ _ pos closed)

theorem Block.suffix (b : Block i t ss d) (ha : 0 ≤ a) (le : a ≤ d) :
    Block i (extend t ss a) ss (d-a) where
  nonneg := by grind
  distinct := b.distinct
  proper := b.proper
  index := b.index
  cover := fun v hv ok => b.cover v hv (available_before _ _ ha ok)
  first := by
    intro c hc
    obtain ⟨l,r,eq,no⟩ := b.first c hc
    exact ⟨l,r,eq,fun v hv yes ok => no v hv yes (available_before _ _ ha ok)⟩
  pays := by
    intro c hc no
    rw [split_step _ _ _ _ _]
    exact b.pays c hc no
  joined := fun c hc S closed => b.joined c hc S (closed_before _ _ ha closed)
  safe := by
    intro c hc e he cut
    simp only [heightSum,height,split_step t ss a d _]
    exact b.safe c hc e he cut

theorem Block.source (b : Block i t ss d) (pos : 0 < d) (hc : c ∈ ss) :
    Available i t c.owner := by
  by_cases fixed : c.owner ∈ i.fixed
  · exact Or.inl fixed
  obtain ⟨ratePos,cap⟩ := b.pays c hc fixed
  rw [mass_extend] at cap
  have := Rat.mul_pos pos ratePos
  exact Or.inr (by grind)

theorem Block.sealed (b : Block i t ss d) (pos : 0 < d) (hc : c ∈ ss) :
    Closed i t c.side := by
  intro e he reached
  apply Classical.byContradiction
  intro cut
  obtain ⟨posRate,bound⟩ := b.safe c hc e he cut
  have := Rat.mul_pos pos posRate
  simp only [heightSum,height,mass_extend] at reached bound
  grind

end KMST.Flow
