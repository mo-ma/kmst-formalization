import KMST.Growth.Degree

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Every current or historical component is a node of one laminar family.
This includes inactive sets of the sampled run even when the corresponding
interval has zero length at the limiting price. -/
namespace KMST.Closure
open Growth

abbrev Mask := Nat → Bool

def Sub (A B : Mask) := ∀ v, A v = true → B v = true
def Apart (A B : Mask) := ∀ v, A v = true → B v = true → False
def Compatible (A B : Mask) := Sub A B ∨ Sub B A ∨ Apart A B

def Laminar (cs : List Site) :=
  ∀ c ∈ cs, ∀ a ∈ cs, Compatible c.side a.side

def Family (F : Tree) (cs : List Site) :=
  Laminar cs ∧ ∀ c ∈ cs, Joined F c.side

variable {A B C : Mask} {i : Input} {s : State} {p : Phase} {c : Site}

theorem Sub.refl (A : Mask) : Sub A A := fun _ h => h
theorem Sub.trans (a : Sub A B) (b : Sub B C) : Sub A C := fun v h => b v (a v h)
theorem Apart.symm (h : Apart A B) : Apart B A := fun v a b => h v b a
theorem Compatible.symm (h : Compatible A B) : Compatible B A := by
  rcases h with sub|sub|dis
  · exact Or.inr (Or.inl sub)
  · exact Or.inl sub
  · exact Or.inr (Or.inr dis.symm)

def Finer (f g : Nat → Nat) := ∀ x y, f x = f y → g x = g y

theorem nested_groups {p q : Phase} (h : Finer p.label q.label) (a b : Nat) :
    Compatible (p.group a).side (q.group b).side := by
  by_cases same : q.label a = q.label b
  · exact Or.inl (fun v hv => beq_iff_eq.mpr ((h _ _ (eq_of_beq hv)).trans same))
  · exact Or.inr (Or.inr (fun v hv hit =>
      same ((h v a (eq_of_beq hv)).symm.trans (eq_of_beq hit))))

def Ordered (s : State) :=
  (∀ p ∈ s.phases, Finer p.label s.color) ∧
  ∀ p ∈ s.phases, ∀ q ∈ s.phases, Finer p.label q.label ∨ Finer q.label p.label

theorem Ordered.stepOrder (h : Ordered s) (i : Input) (b : Alarm) : Ordered (step i s b) := by
  constructor
  · intro p hp x y eq
    apply stays
    rcases List.mem_cons.mp hp with rfl|hp
    · exact eq
    · exact h.1 _ hp _ _ eq
  · intro p hp q hq
    rcases List.mem_cons.mp hp with rfl|hp <;> rcases List.mem_cons.mp hq with rfl|hq
    · exact Or.inl (fun _ _ eq => eq)
    · exact Or.inr (h.1 _ hq)
    · exact Or.inl (h.1 _ hp)
    · exact h.2 _ hp _ hq

theorem run_ordered (i : Input) : Ordered (run i) := by
  have loop (n : Nat) (s : State) (ok : Ordered s) : Ordered (iterate i n s) := by
    induction n generalizing s with
    | zero => exact ok
    | succ n ih =>
      rw [iterate]
      cases next i s with
      | none => exact ok
      | some b => exact ih _ (ok.stepOrder i b)
  exact loop _ initial (by simp [Ordered,initial])

def Historical (i : Input) (c : Site) :=
  ∃ p ∈ (run i).phases, ∃ v, c = p.group v

theorem Historical.compatible {a : Site} (h : Historical i c) (g : Historical i a) :
    Compatible c.side a.side := by
  obtain ⟨p,hp,u,rfl⟩ := h
  obtain ⟨q,hq,v,rfl⟩ := g
  rcases (run_ordered i).2 p hp q hq with pq|qp
  · exact nested_groups pq u v
  · exact (nested_groups qp v u).symm

theorem Historical.joined (h : Historical i c) : Joined (raw i) c.side := by
  obtain ⟨p,hp,v,rfl⟩ := h
  exact phase_joined hp (p.label v)

theorem of_inactive (hc : c ∈ inactive i) : Historical i c := by
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hc
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨_,hp,_,rfl⟩

theorem family_of_history {cs : List Site} (h : ∀ c ∈ cs, Historical i c) : Family (raw i) cs :=
  ⟨fun c hc a ha => (h c hc).compatible (h a ha),fun c hc => (h c hc).joined⟩

theorem inactive_family (i : Input) : Family (raw i) (inactive i) :=
  family_of_history (fun _ hc => of_inactive hc)

end KMST.Closure
