import KMST.Flow.Continuity

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! At a common parameter, the deterministic run pays the exact length
of every edge of both trees. The original inactive sets keep all their
vertex payments even if their witnessing interval has collapsed. -/
namespace KMST.Param
open Growth Search Flow

variable {i : Input} {p : Form} {x z : Rat} {c : Site}

theorem Limiting.inactive_eq (lim : Limiting i p x z)
    {t : Rat} (pos : 0 < t) (le : t ≤ 1) :
    inactive (point i p x) = inactive (point i p (mix x z t)) := by
  obtain ⟨same,_,durations⟩ := lim.reproduce pos le
  have eq := inactive_same durations i p
  rw [at_sample i lim.1,same] at eq
  exact eq

theorem Limiting.final_legal (lim : Limiting i p x z) :
    Legal i p (record i p x).out z := by
  apply closed_legal (x := x)
  intro t lo hi
  have eq := (lim.reproduce lo hi).1
  refine ⟨prices_between lim.1 lim.2.1 lo hi,by rw [eq];exact (run_spec _).1,?_⟩
  rw [eq]
  have loop (j : Input) (n : Nat) (s : State) (h : Nested s) : Nested (iterate j n s) := by
    induction n generalizing s with
    | zero => exact h
    | succ n ih =>
      rw [iterate]
      cases next j s with
      | none => exact h
      | some a => exact ih _ (h.stepNested j a)
  exact loop _ _ initial (by intro _ h;contradiction)

theorem Limiting.tight (lim : Limiting i p x z) (conn : Connected i.G)
    {e : Edge} (he : e ∈ (run (point i p x)).recorded) :
    mass (run (point i p z)).trace (crosses e) = e.weight := by
  rw [← at_sample i lim.1] at he
  rw [← limit_mass conn lim]
  exact (lim.final_legal.2.1.tight e he).2.2

theorem Limiting.exhausted (lim : Limiting i p x z)
    (hc : c ∈ inactive (point i p x)) : Paid (point i p z) (limitTrace i p x z) c := by
  intro v hv yes
  obtain ⟨out,_,inside⟩ := run_paid hc v hv yes
  have same (t : Rat) (lo : 0 < t) (hi : t ≤ 1) :
      p.eval (mix x z t) ≤ (amount (record i p x).out.trace (owner i v)).eval (mix x z t) := by
    rw [amount_eval,← price i (prices_between lim.1 lim.2.1 lo hi)]
    have mem := hc
    rw [lim.inactive_eq lo hi] at mem
    have bound := (run_paid mem v hv yes).2.1
    rw [← (lim.reproduce lo hi).1] at bound
    change mass (realize (record i p x).out.trace (mix x z t)) (owner i v) = _ at bound
    rw [bound];exact Rat.le_refl
  have lower := close_le (f := p) (g := amount (record i p x).out.trace (owner i v))
    (z := z) x same
  rw [amount_eval,← price i lim.2.1] at lower
  refine ⟨out,Rat.le_antisymm (lim.final_legal.2.1.dual.funds _ hv out) lower,?_⟩
  intro y hy
  obtain ⟨⟨s,d⟩,mem,rfl⟩ := List.mem_map.mp hy
  have original : (s,d.eval x) ∈ (run (point i p x)).trace := by
    rw [← at_sample i lim.1];exact realize_mem _ mem
  exact inside (s,d.eval x) original

theorem Limiting.paid (lim : Limiting i p x z) (conn : Connected i.G)
    (hc : c ∈ inactive (point i p x)) (v : Nat) (hv : v ∈ i.vertices) (hit : c.side v = true) :
    mass (run (point i p z)).trace (owner i v) = (point i p z).price := by
  rw [← limit_mass conn lim]
  exact (lim.exhausted hc v hv hit).2.1

theorem Limiting.support (lim : Limiting i p x z) (conn : Connected i.G)
    (q : Test) (pos : 0 < mass (run (point i p z)).trace q) :
    ∃ y ∈ (run (point i p x)).trace, q y.1 = true := by
  rw [← limit_mass conn lim] at pos
  apply Classical.byContradiction
  intro no
  have zero : mass (limitTrace i p x z) q = 0 := by
    apply total_zero
    intro y hy
    obtain ⟨⟨s,d⟩,mem,rfl⟩ := List.mem_map.mp hy
    have original : (s,d.eval x) ∈ (run (point i p x)).trace := by
      rw [← at_sample i lim.1];exact realize_mem _ mem
    have skip : ¬q s = true := fun yes => no ⟨_,original,yes⟩
    simp [term,skip]
  grind

theorem Limiting.no_escape (lim : Limiting i p x z) (conn : Connected i.G)
    (hc : c ∈ inactive (point i p x)) {v : Nat} (hv : v ∈ i.vertices)
    (hit : c.side v = true) (q : Test)
    (avoid : ∀ s : Site, (∀ w, s.side w = true → c.side w = true) → q s = false) :
    mass (run (point i p z)).trace (fun s => owner i v s && q s) = 0 := by
  rw [← limit_mass conn lim]
  apply total_zero
  intro y hy
  have within := (lim.exhausted hc v hv hit).2.2 y hy
  unfold term
  split
  · next yes =>
    obtain ⟨own,test⟩ := Bool.and_eq_true_iff.mp yes
    have eq : y.1.owner = v := eq_of_beq (Bool.and_eq_true_iff.mp own).2
    rw [avoid _ (within eq)] at test
    contradiction
  · rfl

end KMST.Param
