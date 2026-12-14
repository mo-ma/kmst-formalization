import KMST.PrizeFlow.Comparison

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Event times for prize growth. Ordinary tight edges have priority
over simultaneous expirations. A balance alarm spends the component's
entire remaining balance. -/
namespace KMST.PrizeFlow
open Growth

def external (i : Input) (a : Budget) :=
  i.G.edges.filter (fun e => decide (a.cash.color e.u ≠ a.cash.color e.v))

def propose (i : Input) (a : Budget) (e : Edge) :=
  alarm i a.trace (group i a.cash) (.edge e)

def expiry (a : Budget) (u : Nat) : Alarm := ⟨.payer u,a.cash.funds u⟩

def agenda (i : Input) (a : Budget) :=
  (external i a).filterMap (propose i a) ++ (paying i a.cash).map (expiry a)

def next (i : Input) (a : Budget) := earliest (agenda i a)

variable {i : Input} {a : Budget} {z : Alarm} {e : Edge} {u : Nat}

theorem listed (h : next i a = some z) : z ∈ agenda i a := (earliest_le h).1

theorem affordable (h : next i a = some z) (cap : Bounded i a.trace) :
    Affordable i a.cash z.time := by
  constructor
  · rcases List.mem_append.mp (listed h) with edge|price
    · obtain ⟨f,hf,hz⟩ := List.mem_filterMap.mp edge
      have bound := cap _ (List.mem_append_left _ (List.mem_filter.mp hf).1)
      exact (alarm_spec hz (show 0 ≤ f.weight - mass a.trace (crosses f) by grind)).2.1
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp price
      exact Rat.le_of_lt (of_decide_eq_true (List.mem_filter.mp hv).2)
  · intro v hv
    exact (earliest_le h).2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hv,rfl⟩))

theorem stays_bounded (h : next i a = some z) (cap : Bounded i a.trace) :
    Bounded i (a.advance i z.time).trace := by
  have forward (f : Edge) (hf : f ∈ i.G.edges) :
      mass (a.advance i z.time).trace (crosses f) ≤ f.weight := by
    have old := cap f (List.mem_append_left _ hf)
    change mass (extend a.trace (group i a.cash) z.time) (crosses f) ≤ f.weight
    rw [mass_extend]
    by_cases same : a.cash.color f.u = a.cash.color f.v
    · have eq : rate (group i a.cash) (crosses f) = 0 := by
        apply rate_zero
        intro c hc
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
        simp [crosses,cell,same]
      rw [eq,Rat.mul_zero,Rat.add_zero];exact old
    have mem : f ∈ external i a := List.mem_filter.mpr ⟨hf,decide_eq_true same⟩
    cases eq : propose i a f with
    | none =>
      have nn := rate_nonneg (group i a.cash) (crosses f)
      have zero : rate (group i a.cash) (crosses f) = 0 := by
        simp only [propose,alarm,Resource.meter] at eq
        split at eq
        · contradiction
        · split at eq
          · contradiction
          · grind
      rw [zero,Rat.mul_zero,Rat.add_zero];exact old
    | some b =>
      have le := (earliest_le h).2 b (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,mem,eq⟩))
      have bound := Rat.mul_le_mul_of_nonneg_right le (rate_nonneg (group i a.cash) (crosses f))
      have tight : b.time * rate (group i a.cash) (crosses f) =
          f.weight - mass a.trace (crosses f) :=
        (alarm_spec eq (show 0 ≤ f.weight - mass a.trace (crosses f) by grind)).2.2
      grind
  intro f hf
  rcases List.mem_append.mp hf with mem|rev
  · exact forward _ mem
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp rev
  have eq : crosses g.flip = crosses g := by
    funext c;rw [Bool.eq_iff_iff];simp [crosses,Edge.flip,ne_comm]
  rw [eq];exact forward _ hg

theorem edge_hit (h : next i a = some z) (cap : Bounded i a.trace) (eq : z.item = .edge e) :
    e ∈ i.G.edges ∧ a.cash.color e.u ≠ a.cash.color e.v ∧
    mass (a.advance i z.time).trace (crosses e) = e.weight := by
  rcases List.mem_append.mp (listed h) with edge|price
  · obtain ⟨f,hf,hz⟩ := List.mem_filterMap.mp edge
    obtain ⟨mem,ne⟩ := List.mem_filter.mp hf
    have old := cap _ (List.mem_append_left _ mem)
    obtain ⟨id,_,tight⟩ := alarm_spec hz (show 0 ≤ f.weight - mass a.trace (crosses f) by grind)
    have same : f = e := Resource.edge.inj (id.symm.trans eq)
    subst f
    refine ⟨mem,of_decide_eq_true ne,?_⟩
    change z.time * rate (group i a.cash) (crosses e) = e.weight - mass a.trace (crosses e) at tight
    rw [Budget.advance];simp only [mass_extend];grind
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp price
    contradiction

theorem expires (h : next i a = some z) (eq : z.item = .payer u) :
    u ∈ paying i a.cash ∧ z.time = a.cash.funds u := by
  rcases List.mem_append.mp (listed h) with edge|price
  · obtain ⟨f,hf,hz⟩ := List.mem_filterMap.mp edge
    unfold propose alarm at hz
    split at hz
    · cases hz;contradiction
    · split at hz
      · cases hz;contradiction
      · contradiction
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp price
    have same : v = u := Resource.payer.inj eq
    subst v;exact ⟨hv,rfl⟩

theorem stopped (conn : Connected i.G) (ok : Regular i a.cash) (done : next i a = none) :
    Complete i a.cash := by
  let side := (cell a.cash i.root).side
  have same (e : Edge) (he : e ∈ i.G.edges) : side e.u = side e.v := by
    apply Classical.byContradiction
    intro ne
    have diff : a.cash.color e.u ≠ a.cash.color e.v := by
      intro eq;exact ne (by simp [side,cell,eq])
    have present : cell a.cash i.root ∈ group i a.cash :=
      List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩
    have pos : 0 < rate (group i a.cash) (crosses e) := rate_pos present (decide_eq_true ne)
    have any : ∃ b, propose i a e = some b := by
      simp [propose,alarm,Resource.meter,pos]
      split <;> exact ⟨_,rfl⟩
    obtain ⟨b,hb⟩ := any
    have mem : b ∈ agenda i a := List.mem_append_left _
      (List.mem_filterMap.mpr ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true diff⟩,hb⟩)
    rw [earliest_none done] at mem
    contradiction
  obtain ⟨t,tree⟩ := conn
  have path (e : Edge) (he : e ∈ t.edges) : side e.u = side e.v := by
    rcases List.mem_append.mp (tree.tree.in_graph he) with mem|rev
    · exact same _ mem
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp rev
    exact (same _ hf).symm
  intro v hv
  have eq := tree.tree.same_side path v (tree.spans (List.mem_range.mp hv)) _
    (tree.spans i.validRoot)
  simpa [side,cell,ok.rooted] using eq

end KMST.PrizeFlow
