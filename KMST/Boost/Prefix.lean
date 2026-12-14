import KMST.Boost.BalanceBits

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance tunePrefix : Tuning := numerical

open Bit
variable [f : Funding] {i : Input} {s : State} {k : Nat}

def tick (i : Input) (s : State) := match next i s with
  | none => s
  | some b => step i s b

def prefixRun (i : Input) (k : Nat) := iterate i k initial

theorem prefix_step (i : Input) (k : Nat) :
    prefixRun i (k+1) = tick i (prefixRun i k) := by
  suffices ∀ s, iterate i (k+1) s = tick i (iterate i k s) from this _
  induction k with
  | zero => intro s;rw [iterate,iterate];rfl
  | succ k ih =>
    intro s
    conv => lhs;rw [iterate]
    conv => rhs;rw [iterate]
    cases e : next i s with
    | none => simp [tick,e]
    | some => exact ih _

structure Safe (i : Input) (s : State) (k : Nat) : Prop where
  ok : Invariant i s
  phases : s.phases.length ≤ k
  edges : s.recorded.length ≤ k
  leaders : ∀ p ∈ s.phases, p.leaders ⊆ i.vertices ∧ p.leaders.Nodup
  grid : ∃ D n, n ≤ growthBits i k ∧ Grid i s D n

theorem Safe.history (h : Safe i s k) (le : k ≤ 2*i.G.n) :
    s.trace.length ≤ slackBits i :=
  Nat.le_trans h.ok.size (Nat.mul_le_mul_right _ (Nat.le_trans h.phases le))

theorem prefix_safe (i : Input) (le : k ≤ 2*i.G.n) :
    Safe i (prefixRun i k) k := by
  induction k with
  | zero => exact ⟨inv_start i,Nat.le_refl _,Nat.le_refl _,by simp [prefixRun,iterate,initial],
      _,_,Nat.le_refl _,Grid.start i⟩
  | succ k ih =>
    have h := ih (by omega)
    have grow : growthBits i (k+1) = growthBits i k + (slackBits i+2) := by
      simp only [growthBits,Nat.mul_succ,Nat.add_assoc]
    obtain ⟨D,n,small,fit⟩ := h.grid
    rw [prefix_step,tick]
    cases ev : next i (prefixRun i k) with
    | none =>
      exact ⟨h.ok,Nat.le.step h.phases,Nat.le.step h.edges,h.leaders,
        D,n,by rw [grow];omega,fit⟩
    | some b =>
      refine ⟨h.ok.stepInv ev,Nat.succ_le_succ h.phases,?_,?_,_,_,?_,
        fit.move h.ok (h.history (by omega)) ev⟩
      · have := h.edges
        simp only [step]
        cases b.item <;> simp only [List.length_cons] <;> omega
      · exact List.forall_mem_cons.mpr
          ⟨⟨List.filter_sublist.subset,List.nodup_range.sublist List.filter_sublist⟩,h.leaders⟩
      · rw [grow];omega

theorem Safe.bits (h : Safe i s k) (le : k ≤ 2*i.G.n) :
    (∀ x ∈ s.trace, Small (growthBits i (2*i.G.n)) x.2) ∧
    ∀ p ∈ s.phases, Small (growthBits i (2*i.G.n)) p.duration := by
  obtain ⟨D,n,small,fit⟩ := h.grid
  have bound : n ≤ growthBits i (2*i.G.n) :=
    Nat.le_trans small (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)
  exact ⟨fun x hx => ((fit.history _ hx).small fit.pos fit.den).mono bound,
    fun p hp => ((fit.steps _ hp).small fit.pos fit.den).mono bound⟩

end KMST.Boost.Predicted
