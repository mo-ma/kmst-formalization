import KMST.History.Windows

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.History
open Growth Reassignment Support

def row (ws : List Window) (bal : Nat → Rat) (T : Rat) (v : Nat) : Row :=
  ⟨v,old ws v + bal v,T - entry ws v,prior ws v⟩

def actual (ws : List Window) (T : Rat) (v u : Nat) :=
  if v = u then T - entry ws v else prior ws v u

def horizon (ws : List Window) (vs : List Nat) (bal : Nat → Rat) (beta : Rat) :=
  elapsed ws + total bal vs + beta * decrease ws

def candidates (ws : List Window) (vs : List Nat) (bal : Nat → Rat) (beta : Rat) :=
  (sort ws vs).map (row ws bal (horizon ws vs bal beta))

variable {ws : List Window} {vs us : List Nat} {bal : Nat → Rat} {beta T : Rat}

theorem capacity (ok : Clean ws vs) (nd : vs.Nodup) (bal : Nat → Rat) (beta : Rat) :
    total Row.cap (candidates ws vs bal beta) =
      horizon ws vs bal beta + (1-beta)*decrease ws := by
  rw [candidates,total_map,total_perm _ (sort_spec ws vs).1]
  change total (fun v => old ws v + bal v) vs = _
  rw [total_add,total_old ok nd,horizon]
  grind

theorem schedule (ok : Clean ws vs) (nn : ∀ v ∈ vs, 0 ≤ bal v) (late : elapsed ws < T)
    (nd : us.Nodup) (sub : us ⊆ vs) (order : us.Pairwise (fun v u => rank ws u ≤ rank ws v))
    (cover : ∀ v ∈ us, ∀ w ∈ before ws v, w.chosen ∈ us) :
    Valid T (us.map (row ws bal T)) ∧ Matches (actual ws T) (us.map (row ws bal T)) := by
  induction us with
  | nil => exact ⟨trivial,trivial⟩
  | cons v us ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨hv,sub⟩ := List.cons_subset.mp sub
    obtain ⟨earlier,rest⟩ := List.pairwise_cons.mp order
    have keep (u : Nat) (hu : u ∈ v::us) (w : Window) (hw : w ∈ before ws u) :
        w.chosen ∈ us := by
      have h := cover u hu w hw
      have lt := rank_lt hw (ok _ (List.takeWhile_subset _ hw)).2.2.2
      have le : rank ws u ≤ rank ws v := by
        rcases List.mem_cons.mp hu with rfl|hu
        · exact Nat.le_refl _
        · exact earlier u hu
      exact (List.mem_cons.mp h).resolve_left (by intro e;rw [e] at lt;omega)
    obtain ⟨valid,matched⟩ := ih tail sub rest (fun u hu => keep u (List.mem_cons_of_mem _ hu))
    have beforeT := entry_le ok v
    have nonneg : 0 ≤ old ws v := Rat.le_trans (prior_bound ok v v).1 (prior_bound ok v v).2
    have funds := nn _ hv
    simp only [List.map_cons,Valid,Matches]
    refine ⟨⟨?_,?_,?_,?_,valid⟩,?_,?_,matched⟩
    · change 0 ≤ old ws v + bal v;grind
    · change 0 < T - entry ws v;grind
    · rw [total_map]
      change T - entry ws v + total (prior ws v) us = T
      rw [total_prior tail (keep _ List.mem_cons_self)];grind
    · intro y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
      obtain ⟨lo,hi⟩ := prior_bound ok v u
      have := nn u (sub hu)
      exact ⟨lo,show prior ws v u ≤ old ws u + bal u by grind⟩
    · simp [actual,row]
    · intro y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
      have ne : v ≠ u := by intro eq;subst u;contradiction
      simp [row,actual,ne,Ne.symm ne,prior_zero ok (earlier u hu)]

theorem candidates_spec (ok : Clean ws vs) (nd : vs.Nodup)
    (nn : ∀ v ∈ vs, 0 ≤ bal v) (pos : 0 < decrease ws)
    (lo : 0 < beta) (hi : beta ≤ 1) :
    let xs := candidates ws vs bal beta
    let T := horizon ws vs bal beta
    Law (choices xs) ∧ ((choices xs).map Weight.item).Perm vs ∧
    ∀ inside, restricted inside Row.cap xs - avg (choices xs) (used inside xs (actual ws T))
      ≤ (1-beta)*decrease ws := by
  intro xs T
  have bonus := Rat.mul_pos lo pos
  have funds := total_nonneg nn
  have t : 0 ≤ elapsed ws := total_nonneg (fun _ h => (ok _ h).1)
  have late : elapsed ws < T := by unfold T horizon;grind
  obtain ⟨perm,order⟩ := sort_spec ws vs
  have cover (v : Nat) (_ : v ∈ sort ws vs) (w : Window) (hw : w ∈ before ws v) :
      w.chosen ∈ sort ws vs := by
    obtain ⟨_,_,sub,mem⟩ := ok _ (List.takeWhile_subset _ hw)
    exact perm.mem_iff.mpr (sub mem)
  obtain ⟨valid,matched⟩ := schedule ok nn late (perm.nodup_iff.mpr nd) perm.subset order cover
  obtain ⟨law,ids,lost⟩ := choices_spec valid (by grind) hi (Rat.le_of_lt pos)
    (capacity ok nd bal beta) matched
  refine ⟨law,?_,lost⟩
  change ((choices ((sort ws vs).map (row ws bal T))).map Weight.item).Perm vs
  rw [ids]
  simpa [row,Function.comp_def] using perm

end KMST.History
