import KMST.Param.History

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Reconstruct the exact alarm decision, including zero-slack events
with zero rate. The sample and the replay use the same resource order. -/
namespace KMST.Param
open Search Growth

def delay (i : Input) (p : Form) (h : History) (ls : List Nat) (a : Resource) : Form :=
  if rate (sites h ls) (a.meter i) = 2 then (gap i p h a).half else gap i p h a

def enabled (i : Input) (p : Form) (h : History) (ls : List Nat) (x : Rat)
    (a : Resource) : Bool :=
  decide ((gap i p h a).eval x = 0 ∨ 0 < rate (sites h ls) (a.meter i))

def alarmAt (d : Resource → Form) (x : Rat) (a : Resource) : Alarm := ⟨a,(d a).eval x⟩

def proposals (i : Input) (p : Form) (h : History) (ls : List Nat) (x : Rat) :=
  (pending (point i p x) (h.eval x)).filter (enabled i p h ls x)

def diffs (d : Resource → Form) (xs : List Resource) :=
  xs.flatMap fun a => xs.map fun b => (d b).minus (d a)

def choose (d : Resource → Form) (x : Rat) : List Resource → Option Resource
  | [] => none
  | a::xs =>
    match choose d x xs with
    | none => some a
    | some b => if (d a).eval x ≤ (d b).eval x then some a else some b

variable {i : Input} {p : Form} {h : History} {x y : Rat} {ls : List Nat}
  {a : Resource} {d : Resource → Form} {xs : List Resource}

theorem delay_stable (hs : Stable (gaps i p h) x y) (ha : a ∈ i.resources) (ls : List Nat) :
    Same ((delay i p h ls a).eval x) ((delay i p h ls a).eval y) := by
  have g := gap_stable hs ha
  unfold delay
  split
  · rw [eval_half,eval_half];exact g.half
  · exact g

theorem proposals_eq (hx : 0 ≤ p.eval x) (hy : 0 ≤ p.eval y)
    (hs : Stable (gaps i p h) x y) (ls : List Nat) :
    proposals i p h ls x = proposals i p h ls y := by
  rw [proposals,proposals,← pending_eq hx hy hs]
  apply List.filter_congr
  intro a ha
  have same := gap_stable hs (a := a) (List.mem_filter.mp ha).1
  simp only [enabled,same.2]

theorem alarm_eq (hx : 0 ≤ p.eval x) (he : leaders (point i p x) (h.eval x) = ls) (a : Resource) :
    alarm (point i p x) (h.eval x).trace (sites h ls) a =
      if enabled i p h ls x a then some (alarmAt (delay i p h ls) x a) else none := by
  have small : let r := rate (sites h ls) (a.meter i)
               r = 0 ∨ r = 1 ∨ r = 2 := by
    have r := small_rate (point i p x) (h.eval x) a
    have eq : a.meter (point i p x) = a.meter i := by cases a <;> rfl
    rw [batch,he,eq] at r
    exact r
  have same : a.meter (point i p x) = a.meter i := by cases a <;> rfl
  rw [alarm,same,← gap_eval hx]
  simp only [enabled,alarmAt,delay,decide_eq_true_eq]
  dsimp only at small
  rcases small with zero|one|two
  · rw [zero]
    by_cases h₀ : (gap i p h a).eval x = 0 <;> simp [h₀] <;> grind
  · rw [one]
    by_cases h₀ : (gap i p h a).eval x = 0 <;> simp [h₀] <;> grind
  · rw [two]
    by_cases h₀ : (gap i p h a).eval x = 0 <;> simp [h₀] <;> grind

theorem choose_mem (x : Rat) (hc : choose d x xs = some a) : a ∈ xs := by
  induction xs generalizing a with
  | nil => contradiction
  | cons b xs ih =>
    rw [choose] at hc
    cases eq : choose d x xs with
    | none => rw [eq] at hc;cases hc;exact List.mem_cons_self
    | some c =>
      have mem := ih eq
      simp only [eq] at hc
      split at hc
      · cases hc;exact List.mem_cons_self
      · cases hc;exact List.mem_cons_of_mem _ mem

theorem earliest_map (d : Resource → Form) (x : Rat) (xs : List Resource) :
    earliest (xs.map (alarmAt d x)) = (choose d x xs).map (alarmAt d x) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,earliest,ih,choose]
    cases choose d x xs with
    | none => rfl
    | some b =>
      by_cases le : (d a).eval x ≤ (d b).eval x <;> simp [alarmAt,le]

theorem choose_eq (hs : Stable (diffs d xs) x y) : choose d x xs = choose d y xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have pair (u : Resource) (hu : u ∈ a::xs) (v : Resource) (hv : v ∈ a::xs) :
        Same (((d v).minus (d u)).eval x) (((d v).minus (d u)).eval y) :=
      hs _ (List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩)
    have tail : Stable (diffs d xs) x y := by
      intro f hf
      obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp hf
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
      exact pair _ (List.mem_cons_of_mem _ hu) _ (List.mem_cons_of_mem _ hv)
    rw [choose,choose,← ih tail]
    cases eq : choose d x xs with
    | none => rfl
    | some b =>
      have cmp := (pair a List.mem_cons_self b (List.mem_cons_of_mem _ (choose_mem _ eq))).le
      rw [eval_minus,eval_minus] at cmp
      have iff : (d a).eval x ≤ (d b).eval x ↔ (d a).eval y ≤ (d b).eval y := by grind
      simp only [iff]

theorem next_eq (hx : 0 ≤ p.eval x) (he : leaders (point i p x) (h.eval x) = ls) :
    next (point i p x) (h.eval x) =
    (choose (delay i p h ls) x (proposals i p h ls x)).map
      (alarmAt (delay i p h ls) x) := by
  rw [← earliest_map,next,schedule,batch,he,proposals]
  congr 1
  change List.filterMap (alarm (point i p x) _ (sites h ls)) _ = _
  generalize pending (point i p x) (h.eval x) = ys
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    rw [List.filterMap_cons,alarm_eq hx he,List.filter_cons]
    cases enabled i p h ls x a <;> simp [ih]

theorem selected_mem (hc : choose (delay i p h ls) x (proposals i p h ls x) = some a) :
    a ∈ i.resources :=
  (List.mem_filter.mp (List.mem_filter.mp (choose_mem _ hc)).1).1

end KMST.Param
