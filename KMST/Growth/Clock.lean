import KMST.Growth.Dual

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Event scheduling for ordinary growth. A tight edge between two
components is processed at time zero even if both components are inactive. -/
namespace KMST.Growth
variable [funding : Funding]

inductive Resource where
  | edge (e : Edge)
  | payer (v : Nat)
  deriving Repr, DecidableEq

def Input.resources (i : Input) :=
  i.G.edges.map Resource.edge ++ i.vertices.map Resource.payer

def Resource.meter (i : Input) : Resource → Test
  | .edge e => crosses e
  | .payer v => owner i v

def Resource.cap (i : Input) : Resource → Rat
  | .edge e => e.weight
  | .payer v => allowance i v

/-- A live resource is either an external edge or an unfrozen
noncompulsory vertex with remaining funds. Frozen vertices may still
appear in this list but have rate zero and cannot trigger an event. -/
def live (i : Input) (t : Trace) (color : Nat → Nat) : Resource → Bool
  | .edge e => decide (color e.u ≠ color e.v)
  | .payer v => decide (v ∉ i.fixed ∧ mass t (owner i v) < allowance i v)

def slack (i : Input) (t : Trace) (a : Resource) :=
  a.cap i - mass t (a.meter i)

structure Alarm where
  item : Resource
  time : Rat
  deriving Repr

def alarm (i : Input) (t : Trace) (ss : List Site) (a : Resource) : Option Alarm :=
  if slack i t a = 0 then some ⟨a,0⟩
  else if 0 < rate ss (a.meter i) then
    some ⟨a,slack i t a / rate ss (a.meter i)⟩
  else none

/-- The first equal-time alarm wins. The caller lists input edges first. -/
def earliest : List Alarm → Option Alarm
  | [] => none
  | a :: xs =>
    match earliest xs with
    | none => some a
    | some b => if a.time ≤ b.time then some a else some b

theorem earliest_spec (xs : List Alarm) :
    match earliest xs with
    | none => xs = []
    | some a => a ∈ xs ∧ ∀ b ∈ xs, a.time ≤ b.time := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [earliest]
    cases h : earliest xs with
    | none =>
      rw [h] at ih
      change xs = [] at ih
      subst xs
      simp
    | some b =>
      rw [h] at ih
      by_cases le : a.time ≤ b.time <;> simp [le] at ih ⊢ <;> grind

variable {i : Input} {t : Trace} {ss : List Site} {a : Resource} {b : Alarm} {dt : Rat}

theorem alarm_spec (h : alarm i t ss a = some b) (feas : 0 ≤ slack i t a) :
    b.item = a ∧ 0 ≤ b.time ∧ b.time * rate ss (a.meter i) = slack i t a := by
  unfold alarm at h
  split at h
  · cases h
    simp_all
  · split at h
    · next hr =>
      cases h
      have eq := Rat.div_mul_cancel (a := slack i t a) (b := rate ss (a.meter i)) (by grind)
      refine ⟨rfl, Rat.le_of_mul_le_mul_right ?_ hr, eq⟩
      rw [Rat.zero_mul,eq]; exact feas
    · contradiction

theorem earliest_le {xs : List Alarm} (h : earliest xs = some b) :
    b ∈ xs ∧ ∀ z ∈ xs, b.time ≤ z.time := by
  have hh := earliest_spec xs
  rw [h] at hh
  exact hh

theorem earliest_none {xs : List Alarm} (h : earliest xs = none) : xs = [] := by
  have hh := earliest_spec xs
  rw [h] at hh
  exact hh

theorem safe_time {xs : List Resource} (h : earliest (xs.filterMap (alarm i t ss)) = some b)
    (ha : a ∈ xs) (feas : 0 ≤ slack i t a) :
    mass (extend t ss b.time) (a.meter i) ≤ a.cap i := by
  rw [mass_extend]
  cases hm : alarm i t ss a with
  | none =>
    have hz : rate ss (a.meter i) = 0 := by
      have := rate_nonneg ss (a.meter i)
      unfold alarm at hm
      split at hm
      · contradiction
      · split at hm
        · contradiction
        · grind
    rw [hz, Rat.mul_zero]
    unfold slack at feas
    grind
  | some r =>
    have le := (earliest_le h).2 r (List.mem_filterMap.mpr ⟨a,ha,hm⟩)
    have hd := Rat.mul_le_mul_of_nonneg_right le (rate_nonneg ss (a.meter i))
    have eq := (alarm_spec hm feas).2.2
    unfold slack at eq
    grind

theorem attained {xs : List Resource} (h : earliest (xs.filterMap (alarm i t ss)) = some b)
    (feas : ∀ a ∈ xs, 0 ≤ slack i t a) :
    b.item ∈ xs ∧ 0 ≤ b.time ∧ mass (extend t ss b.time) (b.item.meter i) = b.item.cap i := by
  obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp (earliest_le h).1
  obtain ⟨id,pos,tight⟩ := alarm_spec eq (feas a ha)
  rw [id, mass_extend]
  unfold slack at tight
  exact ⟨ha,pos,by grind⟩

end KMST.Growth
