import KMST.Growth.Termination

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! All compulsory vertices have the same total active duration.
Consequently the two orientations of any pair of them receive exactly
equal mass, without needing to synchronize two different growth traces. -/
namespace KMST.Growth
variable [funding : Funding]

def contains (v : Nat) : Test := fun s => s.side v
def separates (a b : Nat) : Test := fun s => s.side a && !s.side b

variable {i : Input} {s : State} {v : Nat}

theorem find_eligible (s : State) (hv : v ∈ i.vertices) (active : eligible i s v = true) :
    ∃ w ∈ leaders i s, s.color w = s.color v := by
  have present : v ∈ priority i :=
    List.mem_cons_of_mem _ (List.mem_append_right _ hv)
  cases eq : leader i s (s.color v) with
  | none =>
    have bad := List.find?_eq_none.mp eq v present
    simp [active] at bad
  | some w =>
    have check := List.find?_some eq
    have same : s.color w = s.color v := eq_of_beq (Bool.and_eq_true_iff.mp check).1
    have hw : w ∈ i.vertices := by
      have mem : w ∈ priority i := List.mem_of_find?_eq_some eq
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_range.mpr i.validRoot
      · rcases List.mem_append.mp mem with hm | hm
        · exact (List.mem_filter.mp hm).1
        · exact hm
    exact ⟨w,List.mem_filter.mpr ⟨hw,by rw [same,eq]; simp⟩,same⟩

theorem find_active (s : State) (hv : v ∈ i.vertices) (fixed : v ∈ i.fixed) :
    ∃ w ∈ leaders i s, s.color w = s.color v :=
  find_eligible s hv (decide_eq_true (Or.inl fixed))

theorem one_rate (s : State) (hv : v ∈ i.vertices) (fixed : v ∈ i.fixed) :
    rate (batch i s) (contains v) = 1 := by
  obtain ⟨w,hw,same⟩ := find_active s hv fixed
  have nd : (leaders i s).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  obtain ⟨l,r,eq⟩ := List.append_of_mem hw
  have other (u : Nat) (hu : u ∈ l ∨ u ∈ r) : s.color u ≠ s.color v := by
    intro color
    have mem : u ∈ leaders i s := by rw [eq]; simp; grind
    have eqSite := unique_site (i := i) (s := s) (x := site s w) (y := site s u)
      (List.mem_map.mpr ⟨w,hw,rfl⟩) (List.mem_map.mpr ⟨u,mem,rfl⟩) (same.trans color.symm)
    have wu : w = u := congrArg Site.owner eqSite
    rw [eq] at nd
    obtain ⟨_,ndr,disj⟩ := List.nodup_append.mp nd
    have fresh := (List.nodup_cons.mp ndr).1
    rcases hu with hu | hu
    · exact disj u hu w List.mem_cons_self wu.symm
    · exact fresh (wu.symm ▸ hu)
  have zero (xs : List Nat) (h : ∀ u ∈ xs, u ∈ l ∨ u ∈ r) :
      rate (xs.map (site s)) (contains v) = 0 := by
    apply rate_zero
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have ne := Ne.symm (other u (h u hu))
    simp [contains,site,ne]
  have h₁ := zero l (fun _ h => Or.inl h)
  have h₂ := zero r (fun _ h => Or.inr h)
  unfold batch
  rw [eq,List.map_append,List.map_cons]
  unfold rate at *
  rw [total_append,total,h₁,h₂]
  simp [site,contains,same,Rat.zero_add,Rat.add_zero]

def EqualTime (i : Input) (t : Trace) : Prop :=
  ∀ a ∈ i.fixed, a ∈ i.vertices → ∀ b ∈ i.fixed, b ∈ i.vertices →
    mass t (contains a) = mass t (contains b)

theorem same_time (i : Input) : EqualTime i (run i).trace := by
  have iter (n : Nat) (s : State) (h : EqualTime i s.trace) :
      EqualTime i (iterate i n s).trace := by
    induction n generalizing s with
    | zero => exact h
    | succ n ih =>
      rw [iterate]
      cases next i s with
      | none => exact h
      | some ev =>
        apply ih
        intro a ha va b hb vb
        simp only [step,mass_extend,one_rate s va ha,one_rate s vb hb,h a ha va b hb vb]
  exact iter _ _ (fun _ _ _ _ _ _ => rfl)

theorem imbalance (t : Trace) (a b : Nat) :
    mass t (separates a b) - mass t (separates b a) = mass t (contains a) - mass t (contains b) := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨s,d⟩ := x
    simp only [mass_cons]
    unfold separates contains at *
    cases sa : s.side a <;> cases sb : s.side b <;> simp <;> grind

theorem symmetric_mass {a b : Nat} (ha : a ∈ i.fixed) (va : a ∈ i.vertices)
    (hb : b ∈ i.fixed) (vb : b ∈ i.vertices) :
    mass (run i).trace (separates a b) = mass (run i).trace (separates b a) := by
  have := same_time i a ha va b hb vb
  have := imbalance (run i).trace a b
  grind

end KMST.Growth
