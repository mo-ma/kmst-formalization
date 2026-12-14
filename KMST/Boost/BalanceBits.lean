import KMST.Growth.Rates
import KMST.Bit.Scaled
import KMST.Param.Input

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance tuneBalanceBits : Tuning := numerical

open Bit
variable [f : Funding] {i : Input} {s : State} {b : Alarm} {D n : Nat}

def values (i : Input) := i.G.edges.map Edge.weight ++ i.vertices.map (allowance i)

def slackBits (i : Input) := 2*i.G.n*i.G.n

def growthBits (i : Input) (k : Nat) := Param.digits (values i) + (slackBits i+2)*k

structure Grid (i : Input) (s : State) (D n : Nat) : Prop where
  pos : 0 < D
  den : D ≤ 2^n
  prices : ∀ x ∈ values i, On D n x
  history : ∀ x ∈ s.trace, On D n x.2
  steps : ∀ p ∈ s.phases, On D n p.duration

theorem Grid.start (i : Input) :
    Grid i initial (Param.common (values i)) (growthBits i 0) := by
  obtain ⟨pos,den,charges⟩ := Param.common_size (values i)
  simp only [growthBits,Nat.mul_zero,Nat.add_zero]
  exact ⟨pos,den,charges,by simp [initial],by simp [initial]⟩

theorem Grid.delay (fit : Grid i s D n) (ok : Invariant i s)
    (le : s.trace.length ≤ slackBits i) (ev : next i s = some b) :
    On (D*2) (n+(slackBits i+2)) b.time := by
  have cap : On D n (b.item.cap i) := by
    apply fit.prices
    have pending := (event_spec ok.dual ev).1
    unfold values
    cases eq : b.item with
    | edge e =>
      rw [eq] at pending
      exact List.mem_append_left _ (List.mem_map_of_mem (pending_info pending).1)
    | payer v =>
      rw [eq] at pending
      exact List.mem_append_right _ (List.mem_map_of_mem (pending_info pending).1)
  have charge : On D (n+slackBits i) (mass s.trace (b.item.meter i)) := by
    refine On.sum ?_ (Nat.le_trans le (Nat.le_of_lt Nat.lt_two_pow_self))
    intro x hx
    unfold term
    split
    · exact fit.history _ hx
    · exact On.zero _ _
  have delta : On D (n+slackBits i+1) (slack i s.trace b.item) :=
    (cap.mono (Nat.le_add_right _ _)).minus charge
  rcases increment ok ev with zero|one|two
  · rw [zero];exact On.zero _ _
  · rw [one];exact (delta.widen (m := 1) (by decide)).mono (by omega)
  · have eq : b.time = slack i s.trace b.item / ((2:Nat) : Rat) := by
      rw [← two]
      grind
    rw [eq]
    exact (delta.divide (by decide)).mono (by omega)

theorem Grid.move (fit : Grid i s D n) (ok : Invariant i s)
    (le : s.trace.length ≤ slackBits i) (ev : next i s = some b) :
    Grid i (step i s b) (D*2) (n+(slackBits i+2)) := by
  have later (x : Rat) (h : On D n x) : On (D*2) (n+(slackBits i+2)) x :=
    (h.widen (m := 1) (by decide)).mono (by omega)
  have delay := fit.delay ok le ev
  refine ⟨Nat.mul_pos fit.pos (by decide),?_,fun x hx => later x (fit.prices _ hx),?_,?_⟩
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul fit.den (Nat.le_trans (by decide : 2 ≤ 2^1)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro x hx
    rcases List.mem_append.mp hx with now|old
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp now
      exact delay
    · exact later _ (fit.history _ old)
  · exact List.forall_mem_cons.mpr ⟨delay,fun p hp => later _ (fit.steps _ hp)⟩

end KMST.Boost.Predicted
