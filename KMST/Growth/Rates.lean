import KMST.Growth.Active

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Every event time is obtained from a slack by dividing by one or two.
Before two endpoints merge the load is exactly the sum of their heights. -/
namespace KMST.Growth

variable {i : Input} {s : State} {e : Edge} {b : Alarm}

theorem rate_eq (ss : List Site) (p : Test) : rate ss p = (ss.countP p : Rat) :=
  total_bit p ss

section
variable [funding : Funding]

theorem vertex_rate (i : Input) (s : State) (v : Nat) :
    rate (batch i s) (contains v) = bit (decide (s.color v ∈ activeIds i s)) := by
  have eq : (batch i s).countP (contains v) = (activeIds i s).count (s.color v) := by
    rw [batch,activeIds,List.count_eq_countP,List.countP_map,List.countP_map]
    apply List.countP_congr
    intro x _
    simp only [Function.comp_apply,contains,site,beq_iff_eq]
    exact eq_comm
  rw [rate_eq,eq,(ids_distinct i s).count]
  by_cases h : s.color v ∈ activeIds i s <;> simp [h,bit]

theorem edge_rate (i : Input) (s : State) (ne : s.color e.u ≠ s.color e.v) :
    rate (batch i s) (crosses e) =
    rate (batch i s) (contains e.u) + rate (batch i s) (contains e.v) := by
  have eq : ∀ a ∈ batch i s, bit (crosses e a) =
      bit (contains e.u a) + bit (contains e.v a) := by
    intro a ha
    have side := (site_info ha).2.2
    have aux (u v : Bool) (no : ¬(u = true ∧ v = true)) :
        bit (decide (u ≠ v)) = bit u + bit v := by
      cases u <;> cases v <;> simp [bit,Rat.zero_add,Rat.add_zero] at *
    apply aux
    rintro ⟨hu,hv⟩
    rw [side] at hu hv
    exact ne ((eq_of_beq hu).trans (eq_of_beq hv).symm)
  exact (total_congr eq).trans (total_add _ _ _)

theorem payer_rate (i : Input) (s : State) (u : Nat) :
    rate (batch i s) (owner i u) = 0 ∨ rate (batch i s) (owner i u) = 1 := by
  have bound : (batch i s).countP (owner i u) ≤ (leaders i s).count u := by
    rw [batch,List.countP_map,List.count_eq_countP]
    apply count_mono
    exact fun _ _ h => (Bool.and_eq_true_iff.mp h).2
  have nd : (leaders i s).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  rw [nd.count] at bound
  have cases' : (batch i s).countP (owner i u) = 0 ∨ (batch i s).countP (owner i u) = 1 :=
    by split at bound <;> omega
  rw [rate_eq];rcases cases' with h|h <;> simp [h]

theorem small_rate (i : Input) (s : State) (a : Resource) :
    let r := rate (batch i s) (a.meter i)
    r = 0 ∨ r = 1 ∨ r = 2 := by
  cases a with
  | payer u => exact (payer_rate i s u).imp_right Or.inl
  | edge e =>
    change rate (batch i s) (crosses e) = 0 ∨ _
    by_cases same : s.color e.u = s.color e.v
    · exact Or.inl (no_internal_load i same)
    · simp only [Resource.meter,edge_rate i s same,vertex_rate,bit]
      split <;> split <;> decide +kernel

theorem increment (ok : Invariant i s) (ev : next i s = some b) :
    b.time = 0 ∨ b.time = slack i s.trace b.item ∨
      2 * b.time = slack i s.trace b.item := by
  obtain ⟨a,_,eq⟩ := List.mem_filterMap.mp (earliest_le ev).1
  unfold alarm at eq
  split at eq
  · cases eq; exact Or.inl rfl
  · split at eq
    · next pos =>
      have tight := (event_spec ok.dual ev).2.2
      simp only [step,mass_extend] at tight
      have small := small_rate i s a
      cases eq
      unfold slack
      dsimp only at *
      grind
    · contradiction

def height (t : Trace) (v : Nat) := mass t (contains v)

end

theorem external_height (nested : Nested s) (ne : s.color e.u ≠ s.color e.v) :
    mass s.trace (crosses e) = height s.trace e.u + height s.trace e.v := by
  have eq : ∀ x ∈ s.trace, term (crosses e) x =
      term (contains e.u) x + term (contains e.v) x := by
    intro x hx
    have no : ¬(x.1.side e.u = true ∧ x.1.side e.v = true) := by
      intro both
      exact ne ((nested _ hx _ both.1).trans (nested _ hx _ both.2).symm)
    have aux (u v : Bool) (h : ¬(u = true ∧ v = true)) :
        (if decide (u ≠ v) then x.2 else 0) =
        (if u then x.2 else 0) + (if v then x.2 else 0) := by
      cases u <;> cases v <;> simp [Rat.zero_add,Rat.add_zero] at *
    exact aux _ _ no
  exact (total_congr eq).trans (total_add _ _ _)

theorem edge_height_le (ok : Invariant i s) (nested : Nested s)
    (he : e ∈ i.G.oriented) (ne : s.color e.u ≠ s.color e.v) :
    height s.trace e.u + height s.trace e.v ≤ e.weight := by
  rw [← external_height nested ne]
  exact ok.dual.loads e he

theorem height_ge_load (t : Trace) (pos : Nonneg t) (e : Edge) :
    mass t (crosses e) ≤ height t e.u + height t e.v := by
  refine Rat.le_trans (mass_mono pos (q := fun a => contains e.u a || contains e.v a) ?_)
    (mass_union pos _ _)
  intro x _ hit
  have ne : x.1.side e.u ≠ x.1.side e.v := of_decide_eq_true hit
  unfold contains
  cases hu : x.1.side e.u <;> cases hv : x.1.side e.v <;> grind

theorem recorded_height (ok : Invariant i s) (he : e ∈ s.recorded) :
    e.weight ≤ height s.trace e.u + height s.trace e.v := by
  rw [← (ok.tight e he).2.2]
  exact height_ge_load _ ok.dual.positive _

end KMST.Growth
