import KMST.Param.Alarms

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Compile an ordinary price run into affine comparisons and durations.
A parameter with the same signs follows the very same choices, down to
the original order of inactive sets supplied to pruning. -/
namespace KMST.Param
open Search Growth

structure Log where
  out : History
  tests : List Form

def active (i : Input) (p : Form) (x : Rat) (h : History) :=
  leaders (point i p x) (h.eval x)

def checks (i : Input) (p : Form) (x : Rat) (h : History) :=
  let ls := active i p x h
  gaps i p h ++ diffs (delay i p h ls) (proposals i p h ls x)

def winner (i : Input) (p : Form) (x : Rat) (h : History) :=
  let ls := active i p x h
  choose (delay i p h ls) x (proposals i p h ls x)

def fire (i : Input) (p : Form) (x : Rat) (h : History) (a : Resource) :=
  let ls := active i p x h
  advance h ls a (delay i p h ls a)

def follow (i : Input) (p : Form) (x : Rat) : Nat → History → Log
  | 0, h => ⟨h,[]⟩
  | n+1,h =>
    let localTests := checks i p x h
    match winner i p x h with
    | none => ⟨h,localTests⟩
    | some a =>
      let later := follow i p x n (fire i p x h a)
      ⟨later.out,localTests ++ later.tests⟩

def record (i : Input) (p : Form) (x : Rat) := follow i p x (2*i.G.n) start

def Durations (h : History) (x y : Rat) :=
  ∀ u ∈ h.phases, Same (u.duration.eval x) (u.duration.eval y)

variable {i : Input} {p : Form} {x y : Rat} {h : History} {a : Resource}

theorem next_replay (hx : 0 ≤ p.eval x) (hy : 0 ≤ p.eval y)
    (stable : Stable (checks i p x h) x y) :
    next (point i p y) (h.eval y) =
      (winner i p x h).map (alarmAt (delay i p h (active i p x h)) y) := by
  obtain ⟨hs,hp⟩ := stable_append.mp stable
  have eq : leaders (point i p y) (h.eval y) = active i p x h := (leaders_eq hx hy hs).symm
  rw [next_eq hy eq,← proposals_eq hx hy hs,← choose_eq hp]
  rfl

theorem fire_eval (hx : 0 ≤ p.eval x) (hy : 0 ≤ p.eval y)
    (stable : Stable (checks i p x h) x y) (a : Resource) :
    (fire i p x h a).eval y = step (point i p y) (h.eval y)
      (alarmAt (delay i p h (active i p x h)) y a) :=
  advance_eval _ _ (leaders_eq hx hy (i := i) (p := p) (h := h)
    (stable_append.mp stable).1).symm

theorem fire_durations (stable : Stable (checks i p x h) x y) (prev : Durations h x y)
    (hit : winner i p x h = some a) : Durations (fire i p x h a) x y :=
  List.forall_mem_cons.mpr ⟨delay_stable (stable_append.mp stable).1 (selected_mem hit) _,prev⟩

theorem follow_replay (hx : 0 ≤ p.eval x) (hy : 0 ≤ p.eval y)
    (n : Nat) (hs : Stable (follow i p x n h).tests x y)
    (prev : Durations h x y) :
    (follow i p x n h).out.eval y = iterate (point i p y) n (h.eval y) ∧
    Durations (follow i p x n h).out x y := by
  induction n generalizing h with
  | zero => exact ⟨rfl,prev⟩
  | succ n ih =>
    rw [follow] at hs ⊢
    rw [iterate]
    cases eq : winner i p x h with
    | none =>
      rw [eq] at hs
      change Stable (checks i p x h) x y at hs
      rw [next_replay hx hy hs,eq]
      exact ⟨rfl,prev⟩
    | some a =>
      rw [eq] at hs
      obtain ⟨now,later⟩ := stable_append.mp hs
      rw [next_replay hx hy now,eq]
      obtain ⟨same,times⟩ := ih later (fire_durations now prev eq)
      rw [fire_eval hx hy now] at same
      exact ⟨same,times⟩

theorem replay (hx : 0 ≤ p.eval x) (hy : 0 ≤ p.eval y)
    (hs : Stable (record i p x).tests x y) :
    (record i p x).out.eval y = run (point i p y) ∧ Durations (record i p x).out x y :=
  follow_replay hx hy _ hs (by intro _ h;contradiction)

theorem at_sample (i : Input) (hx : 0 ≤ p.eval x) :
    (record i p x).out.eval x = run (point i p x) :=
  (replay hx hx (i := i) (fun _ _ => Same.refl _)).1

theorem inactive_same (ok : Durations h x y) (i : Input) (p : Form) :
    (h.eval x).phases.flatMap (fun u => u.inactive (point i p x)) =
    (h.eval y).phases.flatMap (fun u => u.inactive (point i p y)) := by
  simp only [History.eval,List.flatMap_map]
  have eq (u : Interval) (hu : u ∈ h.phases) :
      (u.eval x).inactive (point i p x) = (u.eval y).inactive (point i p y) := by
    have same := (ok u hu).1
    have idle : (u.eval x).idle = (u.eval y).idle := by
      funext v
      exact congrArg (fun b : Bool => b && !(u.leaders.any fun w => u.label w == u.label v))
        (decide_eq_decide.mpr same)
    rw [Phase.inactive,Phase.inactive,idle]
    rfl
  rw [List.flatMap_def,List.flatMap_def,List.map_congr_left eq]

theorem pruned_eq (hx : 0 ≤ p.eval x) (hy : 0 ≤ p.eval y)
    (hs : Stable (record i p x).tests x y) :
    pruned (point i p x) = pruned (point i p y) := by
  obtain ⟨same,times⟩ := replay hx hy hs
  have inactiveEq := inactive_same times i p
  rw [same,at_sample i hx] at inactiveEq
  unfold pruned prune inactive raw
  rw [inactiveEq,← same,← at_sample i hx]
  rfl

theorem replay_mass (hx : 0 ≤ p.eval x) (hy : 0 ≤ p.eval y)
    (hs : Stable (record i p x).tests x y) (q : Test) :
    (amount (record i p x).out.trace q).eval y = mass (run (point i p y)).trace q := by
  rw [← (replay hx hy hs).1,amount_eval];rfl

end KMST.Param
