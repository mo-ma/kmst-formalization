import KMST.Support.Allocate

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Each window is a past interval on which the groups being
identified have a fixed list of old representatives. A provisional
choice is needed only before the new suffix representative enters. -/
namespace KMST.History
open Growth Reassignment Support

structure Window where
  width : Rat
  reps : List Nat
  chosen : Nat

def Clean (ws : List Window) (vs : List Nat) :=
  ∀ w ∈ ws, 0 ≤ w.width ∧ w.reps.Nodup ∧ w.reps ⊆ vs ∧ w.chosen ∈ w.reps

def before (ws : List Window) (v : Nat) :=
  ws.takeWhile (fun w => decide (v ∉ w.reps))

def rank (ws : List Window) (v : Nat) := (before ws v).length
def entry (ws : List Window) (v : Nat) := total Window.width (before ws v)
def elapsed (ws : List Window) := total Window.width ws

def prior (ws : List Window) (v u : Nat) :=
  total (fun w => if u = w.chosen then w.width else 0) (before ws v)

def old (ws : List Window) (u : Nat) :=
  total (fun w => if u ∈ w.reps then w.width else 0) ws

def decrease (ws : List Window) :=
  total (fun w => (w.reps.length : Rat) * w.width - w.width) ws

def earlier (ws : List Window) (v u : Nat) := decide (rank ws u ≤ rank ws v)
def sort (ws : List Window) (vs : List Nat) := vs.mergeSort (earlier ws)

variable {ws : List Window} {us vs : List Nat} {w : Window} {u v : Nat}

theorem rank_lt (hw : w ∈ before ws v) (hu : u ∈ w.reps) : rank ws u < rank ws v := by
  unfold rank
  induction ws with
  | nil => contradiction
  | cons x ws ih =>
    simp only [before,List.takeWhile_cons,decide_eq_true_eq] at hw ⊢
    split at hw
    · rename_i hv
      rw [if_pos hv,List.length_cons]
      by_cases h : u ∈ x.reps
      · simp [h]
      · rw [if_pos h,List.length_cons]
        apply Nat.succ_lt_succ
        exact ih ((List.mem_cons.mp hw).resolve_left (by intro e;subst x;contradiction))
    · contradiction

theorem prior_zero (ok : Clean ws vs) (le : rank ws v ≤ rank ws u) : prior ws v u = 0 := by
  apply total_zero
  intro b hb
  have h := ok _ (List.takeWhile_subset _ hb)
  split
  · rename_i eq
    have lt := rank_lt hb (show u ∈ b.reps by rw [eq];exact h.2.2.2)
    omega
  · rfl

theorem entry_le (ok : Clean ws vs) (v : Nat) : entry ws v ≤ elapsed ws := by
  have nn : 0 ≤ total Window.width (ws.dropWhile (fun w => decide (v ∉ w.reps))) :=
    total_nonneg (fun _ h => (ok _ (List.dropWhile_subset _ h)).1)
  have eq : entry ws v + total Window.width (ws.dropWhile (fun w => decide (v ∉ w.reps))) =
      elapsed ws := by rw [entry,before,← total_append,List.takeWhile_append_dropWhile];rfl
  grind

theorem prior_bound (ok : Clean ws vs) (v u : Nat) : 0 ≤ prior ws v u ∧ prior ws v u ≤ old ws u := by
  constructor
  · apply total_nonneg
    intro b hb
    split
    · exact (ok _ (List.takeWhile_subset _ hb)).1
    · exact Rat.le_refl
  induction ws with
  | nil => exact Rat.le_refl
  | cons w ws ih =>
    obtain ⟨⟨nn,_,_,hc⟩,tail⟩ := List.forall_mem_cons.mp ok
    have le := ih tail
    have nonneg : 0 ≤ old ws u := by
      apply total_nonneg
      intro b hb
      split
      · exact (tail _ hb).1
      · exact Rat.le_refl
    simp only [prior,before,old,List.takeWhile_cons,decide_eq_true_eq] at le nonneg ⊢
    split <;> simp only [total] <;> grind

theorem sort_spec (ws : List Window) (vs : List Nat) :
    (sort ws vs).Perm vs ∧
    (sort ws vs).Pairwise (fun v u => rank ws u ≤ rank ws v) := by
  refine ⟨List.mergeSort_perm _ _,?_⟩
  have tr : ∀ a b c, earlier ws a b = true → earlier ws b c = true → earlier ws a c = true := by
    simp only [earlier,decide_eq_true_eq];intros;omega
  have all : ∀ a b, (earlier ws a b || earlier ws b a) = true := by
    simp only [earlier,Bool.or_eq_true,decide_eq_true_eq];intros;omega
  exact (List.pairwise_mergeSort tr all vs).imp (fun h => of_decide_eq_true h)

theorem once (vs : List Nat) (nd : vs.Nodup) (v : Nat) (d : Rat) :
    total (fun u => if u = v then d else 0) vs = if v ∈ vs then d else 0 := by
  induction vs with
  | nil => simp [total]
  | cons u vs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [total,ih tail]
    by_cases eq : u = v
    · subst u;simp [fresh,Rat.add_zero]
    · simp [eq,Ne.symm eq,Rat.zero_add]

theorem many (nd : vs.Nodup) (distinct : us.Nodup) (sub : us ⊆ vs) (d : Rat) :
    total (fun u => if u ∈ us then d else 0) vs = (us.length : Rat)*d := by
  induction us with
  | nil => simp [Rat.zero_mul];exact total_zero (by simp)
  | cons v us ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨mem,sub⟩ := List.cons_subset.mp sub
    have split (u : Nat) :
        (if u ∈ v::us then d else 0) = (if u = v then d else 0) + (if u ∈ us then d else 0) := by
      by_cases h : u = v
      · subst u;simp [fresh,Rat.add_zero]
      · simp [h,Rat.zero_add]
    simp only [split,total_add,once vs nd v d,if_pos mem,ih tail sub,List.length_cons,
      Rat.natCast_add]
    grind

theorem total_old (ok : Clean ws vs) (nd : vs.Nodup) :
    total (old ws) vs = elapsed ws + decrease ws := by
  induction ws with
  | nil =>
    have h : total (old []) vs = 0 := total_zero (fun _ _ => rfl)
    rw [h];simp [elapsed,decrease,total,Rat.add_zero]
  | cons w ws ih =>
    obtain ⟨⟨_,distinct,sub,_⟩,rest⟩ := List.forall_mem_cons.mp ok
    have eq := ih rest
    have old_cons : old (w::ws) = fun u => (if u ∈ w.reps then w.width else 0) + old ws u := rfl
    rw [old_cons,total_add,many nd distinct sub,eq]
    simp only [elapsed,decrease,total];grind

theorem total_prior (nd : us.Nodup) (covers : ∀ w ∈ before ws v, w.chosen ∈ us) :
    total (prior ws v) us = entry ws v := by
  unfold prior entry
  generalize before ws v = bs at *
  induction bs with
  | nil => exact total_zero (fun _ _ => rfl)
  | cons b bs ih =>
    obtain ⟨mem,rest⟩ := List.forall_mem_cons.mp covers
    simp only [total,total_add,once us nd b.chosen b.width,if_pos mem,ih rest]

end KMST.History
