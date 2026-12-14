import KMST.Flow.Unique

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Closed inequalities of a trace persist when approaching an
endpoint through rational convex combinations. This supplies the
ordinary invariant for the limiting states, including zero intervals. -/
namespace KMST.Param
open Growth Search

def Along (x z : Rat) (P : Rat → Prop) := ∀ t : Rat, 0 < t → t ≤ 1 → P (mix x z t)

variable {x z : Rat} {f g : Form} {i : Input} {p : Form} {h : History}

theorem Along.sample {P : Rat → Prop} (a : Along x z P) : P x := by
  have H := a 1 (by decide) Rat.le_refl
  have eq : mix x z 1 = x := by unfold mix;grind
  rw [eq] at H;exact H

theorem close_nonneg (ok : Along x z (fun y => 0 ≤ f.eval y)) : 0 ≤ f.eval z := by
  have base : 0 ≤ f.eval x := ok.sample
  apply Classical.byContradiction
  intro bad
  let den := 2 * (f.eval x - f.eval z)
  have pos : 0 < den := by unfold den;grind
  let t := -f.eval z / den
  have eq : t * den = -f.eval z := Rat.div_mul_cancel (by grind)
  have lo : 0 < t := Rat.lt_of_mul_lt_mul_right (by grind) (Rat.le_of_lt pos)
  have hi : t ≤ 1 := Rat.le_of_mul_le_mul_right (by unfold den at *;grind) pos
  have : 0 ≤ f.eval (mix x z t) := ok t lo hi
  rw [mix_eval] at this
  unfold den at eq
  grind

theorem close_le (x : Rat) (ok : Along x z (fun y => f.eval y ≤ g.eval y)) :
    f.eval z ≤ g.eval z := by
  have bound : Along x z (fun y => 0 ≤ (g.minus f).eval y) := by
    intro t lo hi
    rw [eval_minus]
    have := ok t lo hi;grind
  have := close_nonneg bound
  rw [eval_minus] at this;grind

def Legal (i : Input) (p : Form) (h : History) (y : Rat) :=
  0 ≤ p.eval y ∧ Growth.Invariant (point i p y) (h.eval y) ∧ Nested (h.eval y)

theorem price (i : Input) (ok : 0 ≤ p.eval z) : (point i p z).price = p.eval z :=
  if_pos ok

theorem realize_mem {T : Charges} {c : Site} {d : Form} (y : Rat) (mem : (c,d) ∈ T) :
    (c,d.eval y) ∈ realize T y := List.mem_map.mpr ⟨_,mem,rfl⟩

theorem closed_dual (valid : Along x z (Legal i p h)) (hz : 0 ≤ p.eval z) :
    Dual (point i p z) (h.eval z).trace where
  positive := by
    intro a ha
    obtain ⟨⟨c,d⟩,hc,rfl⟩ := List.mem_map.mp ha
    exact close_nonneg (x := x) (f := d)
      (fun t lo hi => (valid t lo hi).2.1.dual.positive _ (realize_mem _ hc))
  index := by
    intro a ha
    obtain ⟨⟨c,d⟩,hc,rfl⟩ := List.mem_map.mp ha
    exact valid.sample.2.1.dual.index (c,d.eval x) (realize_mem x hc)
  loads := by
    intro e he
    have bound : Along x z (fun y =>
        (amount h.trace (crosses e)).eval y ≤ (Form.constant e.weight).eval y) := by
      intro t lo hi
      rw [amount_eval,eval_constant]
      exact (valid t lo hi).2.1.dual.loads e he
    have result := close_le x bound
    rw [amount_eval,eval_constant] at result
    exact result
  funds := by
    intro v hv out
    have bound : Along x z (fun y =>
        (amount h.trace (owner i v)).eval y ≤ p.eval y) := by
      intro t lo hi
      obtain ⟨hp,ok,_⟩ := valid t lo hi
      rw [amount_eval,← price i hp]
      exact ok.dual.funds v hv out
    have result := close_le x bound
    rw [amount_eval] at result
    rw [allowance_uniform,price i hz]
    exact result

theorem closed_legal (valid : Along x z (Legal i p h)) : Legal i p h z := by
  obtain ⟨_,orig,nested⟩ := valid.sample
  have hz := close_nonneg (x := x) (z := z) (f := p) (fun t lo hi => (valid t lo hi).1)
  have d := closed_dual valid hz
  refine ⟨hz,⟨d,orig.inRange,orig.stable,?_,orig.closure,?_⟩,?_⟩
  · intro e he
    obtain ⟨mem,eq,_⟩ := orig.tight e he
    refine ⟨mem,eq,Rat.le_antisymm (d.loads _ (List.mem_append_left _ mem)) ?_⟩
    have bound : Along x z (fun y =>
        (Form.constant e.weight).eval y ≤ (amount h.trace (crosses e)).eval y) := by
      intro t lo hi
      rw [amount_eval,eval_constant]
      have eq : mass (realize h.trace (mix x z t)) (crosses e) = e.weight :=
        ((valid t lo hi).2.1.tight e he).2.2
      rw [eq];exact Rat.le_refl
    have result := close_le x bound
    rw [amount_eval,eval_constant] at result
    exact result
  · simpa only [History.eval,realize,List.length_map] using orig.size
  · intro a ha
    obtain ⟨⟨c,d⟩,hc,rfl⟩ := List.mem_map.mp ha
    exact nested (c,d.eval x) (realize_mem x hc)

end KMST.Param
