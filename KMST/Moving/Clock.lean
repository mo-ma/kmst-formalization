import KMST.Moving.Model

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The sign tests for an edge segment include the constant-price
checks for the original graph, so the same payer replay lemmas apply. -/
namespace KMST.Moving
open Growth Search Param

def pick (f : Slot → Form) (x : Rat) : List Slot → Option Slot
  | [] => none
  | a::xs =>
    match pick f x xs with
    | none => some a
    | some b => if (f a).eval x ≤ (f b).eval x then some a else some b

def stamp (f : Slot → Form) (x : Rat) (a : Slot) : Alarm := ⟨a.eval x,(f a).eval x⟩

def keep (g : Segment) (h : Draft) (x : Rat) (a : Slot) :=
  live (g.atFee x) (h.eval x).trace h.body.color (a.eval x)

def armed (g : Segment) (h : Draft) (x : Rat) (ls : List Nat) (a : Slot) :=
  decide ((slackLine g h a).eval x = 0 ∨ 0 < rate (sites h.body ls) (a.meter g))

def proposals (g : Segment) (h : Draft) (x : Rat) (ls : List Nat) :=
  ((slots g).filter (keep g h x)).filter (armed g h x ls)

def winner (g : Segment) (h : Draft) (x : Rat) :=
  pick (waitLine g h (crew g x h)) x (proposals g h x (crew g x h))

def diffs (f : Slot → Form) (xs : List Slot) :=
  xs.flatMap fun a => xs.map fun b => (f b).minus (f a)

def checks (g : Segment) (h : Draft) (x : Rat) :=
  let ls := crew g x h
  Param.checks g.input g.price x h.body ++
    ((slots g).map (slackLine g h) ++ diffs (waitLine g h ls) (proposals g h x ls))

variable {g : Segment} {h : Draft} {x y : Rat} {a : Slot} {xs : List Slot} {f : Slot → Form}

theorem pick_mem (eq : pick f x xs = some a) : a ∈ xs := by
  induction xs generalizing a with
  | nil => contradiction
  | cons b xs ih =>
    rw [pick] at eq
    cases tail : pick f x xs with
    | none => rw [tail] at eq;cases eq;exact List.mem_cons_self
    | some c =>
      simp only [tail] at eq
      split at eq
      · cases eq;exact List.mem_cons_self
      · cases eq;exact List.mem_cons_of_mem _ (ih tail)

theorem selected (eq : winner g h x = some a) : a ∈ slots g :=
  (List.mem_filter.mp (List.mem_filter.mp (pick_mem eq)).1).1

theorem pick_same (stable : Stable (diffs f xs) x y) : pick f x xs = pick f y xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have pair (s : Slot) (hs : s ∈ a::xs) (t : Slot) (ht : t ∈ a::xs) :
        Same (((f t).minus (f s)).eval x) (((f t).minus (f s)).eval y) :=
      stable _ (List.mem_flatMap.mpr ⟨_,hs,List.mem_map.mpr ⟨_,ht,rfl⟩⟩)
    have rest : Stable (diffs f xs) x y := by
      intro u hu
      obtain ⟨s,hs,mem⟩ := List.mem_flatMap.mp hu
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
      exact pair _ (List.mem_cons_of_mem _ hs) _ (List.mem_cons_of_mem _ ht)
    rw [pick,pick,← ih rest]
    cases eq : pick f x xs with
    | none => rfl
    | some b =>
      have cmp := (pair a List.mem_cons_self b (List.mem_cons_of_mem _ (pick_mem eq))).le
      rw [eval_minus,eval_minus] at cmp
      have iff : (f a).eval x ≤ (f b).eval x ↔ (f a).eval y ≤ (f b).eval y := by grind
      simp only [iff]

theorem earliest_stamp (f : Slot → Form) (x : Rat) (xs : List Slot) :
    earliest (xs.map (stamp f x)) = (pick f x xs).map (stamp f x) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,earliest,ih,pick]
    cases pick f x xs with
    | none => rfl
    | some b => by_cases le : (f a).eval x ≤ (f b).eval x <;> simp [stamp,le]

theorem alarm_eq (g : Segment) (h : Draft) (a : Slot) (nn : 0 ≤ x) :
    alarm (g.atFee x) (h.eval x).trace (group g x h) (a.eval x) =
    if armed g h x (crew g x h) a then some (stamp (waitLine g h (crew g x h)) x a) else none := by
  have small := small_rate (g.atFee x) (h.eval x) (a.eval x)
  rw [batch_eq,meter_eq] at small
  rw [alarm,meter_eq,← slack_eq g h a nn]
  simp only [armed,stamp,waitLine,decide_eq_true_eq,group] at *
  rcases small with zero|one|two
  · rw [zero]
    by_cases hz : (slackLine g h a).eval x = 0 <;> simp [hz] <;> grind
  · rw [one]
    by_cases hz : (slackLine g h a).eval x = 0 <;> simp [hz] <;> grind
  · rw [two]
    by_cases hz : (slackLine g h a).eval x = 0 <;> simp [hz] <;> grind

theorem next_eq (g : Segment) (h : Draft) (nn : 0 ≤ x) :
    next (g.atFee x) (h.eval x) =
      (winner g h x).map (stamp (waitLine g h (crew g x h)) x) := by
  rw [winner,← earliest_stamp,next,schedule,batch_eq,pending,resources,proposals]
  congr 1
  rw [List.filter_map]
  change List.filterMap _ (((slots g).filter (keep g h x)).map _) = _
  generalize (slots g).filter (keep g h x) = ys
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    rw [List.map_cons,List.filterMap_cons,alarm_eq g h a nn,List.filter_cons]
    cases armed g h x (crew g x h) a <;> simp [ih]

end KMST.Moving
