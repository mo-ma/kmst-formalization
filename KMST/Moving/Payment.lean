import KMST.Moving.Path

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Moving
open Growth Search Param Flow Closure Bridge
variable {g : Segment} {x z : Rat} {c d : Site} {v : Nat}

theorem Limit.inactive_eq (lim : Limit g x z) {t : Rat} (lo : 0 < t) (hi : t ≤ 1) :
    inactive (g.atFee x) = inactive (g.atFee (mix x z t)) := by
  obtain ⟨same,times⟩ := lim.reproduce lo hi
  unfold inactive
  rw [← sample g lim.1,← same]
  exact inactive_same times g.input g.price

theorem Limit.exhausted (lim : Limit g x z) (conn : Connected g.input.G)
    (hc : c ∈ inactive (g.atFee x)) : Paid (g.atFee z) ((history g x z).trace) c := by
  intro v hv yes
  obtain ⟨out,_,inside⟩ := run_paid hc v hv yes
  have same (t : Rat) (lo : 0 < t) (hi : t ≤ 1) :
      g.price.eval (mix x z t) ≤ (amount (record g x).out.body.trace (owner g.input v)).eval (mix x z t) := by
    rw [amount_eval,Segment.price,eval_constant]
    have mem := hc
    rw [lim.inactive_eq lo hi] at mem
    have bound := (run_paid mem v hv yes).2.1
    change mass (run (g.atFee (mix x z t))).trace (owner g.input v) = g.input.price at bound
    rw [← (lim.reproduce lo hi).1] at bound
    change mass (realize (record g x).out.body.trace (mix x z t)) (owner g.input v) = _ at bound
    rw [bound];exact Rat.le_refl
  have lower := close_le (f := g.price) (g := amount (record g x).out.body.trace (owner g.input v))
    (z := z) x same
  rw [amount_eval,Segment.price,eval_constant] at lower
  refine ⟨out,Rat.le_antisymm ((lim.path conn).1.2.2.1.dual.funds _ hv out) lower,?_⟩
  intro y hy
  obtain ⟨⟨s,d⟩,mem,rfl⟩ := List.mem_map.mp hy
  have original : (s,d.eval x) ∈ (run (g.atFee x)).trace := by
    rw [← sample g lim.1];exact realize_mem _ mem
  exact inside (s,d.eval x) original

theorem Limit.support (lim : Limit g x z) (conn : Connected g.input.G)
    (hc : c ∈ Bridge.active (g.atFee z)) : c ∈ positive (history g x z).trace :=
  transfer (run_spec _).1.dual.positive (lim.equal conn).symm hc

theorem Limit.historical (lim : Limit g x z) (conn : Connected g.input.G)
    (hc : c ∈ Bridge.active (g.atFee z)) : Historical (g.atFee x) c := by
  obtain ⟨t,ht,_⟩ := positive_iff.mp (lim.support conn hc)
  obtain ⟨⟨s,f⟩,mem,eq⟩ := List.mem_map.mp ht
  have e : s = c := (Prod.mk.inj eq).1
  subst s
  apply Bridge.historical (d := f.eval x)
  rw [← sample g lim.1]
  exact realize_mem _ mem

theorem limiting_inside (lim : Limit g x z) (conn : Connected g.input.G)
    (mem : d ∈ inactive (g.atFee x)) (hv : v ∈ g.input.vertices) (yes : d.side v = true)
    (hc : c ∈ Bridge.active (g.atFee z)) (own : c.owner = v) : Sub c.side d.side := by
  obtain ⟨t,ht,_⟩ := positive_iff.mp (lim.support conn hc)
  exact (lim.exhausted conn mem _ hv yes).2.2 (c,t) ht own

theorem limiting_funded (lim : Limit g x z) (conn : Connected g.input.G)
    (mem : d ∈ inactive (g.atFee x)) : Funded (g.atFee z) d := by
  intro v hv hit
  obtain ⟨out,paid,_⟩ := lim.exhausted conn mem v hv hit
  rw [lim.equal conn] at paid
  exact ⟨out,paid,fun _ hc own w _ => limiting_inside lim conn mem hv hit hc own w⟩

end KMST.Moving
