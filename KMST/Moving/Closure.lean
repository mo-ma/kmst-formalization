import KMST.Moving.Replay

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Closed constraints for a moving shortcut. Every recorded arc is
tracked by its original symbolic occurrence, including parallel edges. -/
namespace KMST.Moving
open Growth Search Param Flow

def Legal (g : Segment) (h : Draft) (y : Rat) : Prop :=
  0 ≤ y ∧ h.taken ⊆ arcs g ∧ Growth.Invariant (g.atFee y) (h.eval y) ∧ Nested (h.eval y)

variable {g : Segment} {h : Draft} {x z : Rat} {a : Slot}

theorem taken (ok : h.taken ⊆ arcs g) (eq : winner g h x = some a) :
    (advance g x h a).taken ⊆ arcs g := by
  have mem := selected eq
  cases a with
  | payer => exact ok
  | edge e =>
    have he : e ∈ arcs g := by simpa [slots] using mem
    exact List.cons_subset.mpr ⟨he,ok⟩

def durationLine (g : Segment) (x : Rat) (h : Draft) (a : Slot) :=
  waitLine g h (crew g x h) a

theorem next_legal (prev : Along x z (Legal g h)) (localRows : weak (rows x (checks g h x)) z)
    (hit : winner g h x = some a) :
    Along x z (Legal g (advance g x h a)) ∧ 0 ≤ (durationLine g x h a).eval z := by
  have each (t : Rat) (lo : 0 < t) (hi : t ≤ 1) :
      Legal g (advance g x h a) (mix x z t) ∧ 0 ≤ (durationLine g x h a).eval (mix x z t) := by
    obtain ⟨nn,sub,ok,nested⟩ := prev t lo hi
    obtain ⟨same,ev,_⟩ := replay_step (replay_signs localRows lo hi)
    have next := next_eq g h nn
    rw [← ev,hit,Option.map_some,← same] at next
    refine ⟨⟨nn,taken sub hit,?_,?_⟩,(event_spec ok.dual next).2.1⟩
    · rw [advance_eval a same];exact ok.stepInv next
    · rw [advance_eval a same];exact nested.stepNested _ _
  exact ⟨fun t lo hi => (each t lo hi).1,
    close_nonneg (x := x) (fun t lo hi => (each t lo hi).2)⟩

theorem closed_dual (valid : Along x z (Legal g h)) (nn : 0 ≤ z) :
    Dual (g.atFee z) (h.eval z).trace where
  positive := by
    intro b hb
    obtain ⟨⟨c,d⟩,mem,rfl⟩ := List.mem_map.mp hb
    exact close_nonneg (x := x) (f := d)
      (fun t lo hi => (valid t lo hi).2.2.1.dual.positive _ (realize_mem _ mem))
  index := by
    intro b hb
    obtain ⟨⟨c,d⟩,mem,rfl⟩ := List.mem_map.mp hb
    exact valid.sample.2.2.1.dual.index (c,d.eval x) (realize_mem x mem)
  loads := by
    have forward (e : Edge) (he : e ∈ (g.atFee z).G.edges) :
        mass (h.eval z).trace (crosses e) ≤ e.weight := by
      rw [arc_list] at he
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
      have bound : Along x z (fun y =>
          (amount h.body.trace (crosses u.edge)).eval y ≤ u.fee.eval y) := by
        intro t lo hi
        obtain ⟨hy,_,ok,_⟩ := valid t lo hi
        rw [amount_eval,← fee_ok u hy]
        exact ok.dual.loads _ (List.mem_append_left _ (by
          rw [arc_list];exact List.mem_map.mpr ⟨_,hu,rfl⟩))
      have le := close_le x bound
      rw [amount_eval,← fee_ok u nn] at le
      exact le
    intro e he
    rcases List.mem_append.mp he with orig|rev
    · exact forward _ orig
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp rev
    have eq : crosses f.flip = crosses f := by
      funext c;rw [Bool.eq_iff_iff];simp [crosses,Edge.flip,ne_comm]
    rw [eq];exact forward _ hf
  funds := by
    intro w hw out
    have bound : Along x z (fun y =>
        (amount h.body.trace (owner g.input w)).eval y ≤ g.price.eval y) := by
      intro t lo hi
      rw [amount_eval,Segment.price,eval_constant]
      exact (valid t lo hi).2.2.1.dual.funds w hw out
    have le := close_le x bound
    rw [amount_eval,Segment.price,eval_constant] at le
    exact le

theorem closed_legal (valid : Along x z (Legal g h)) (nn : 0 ≤ z) : Legal g h z := by
  obtain ⟨_,sub,orig,nested⟩ := valid.sample
  have dual := closed_dual valid nn
  refine ⟨nn,sub,⟨dual,orig.inRange,orig.stable,?_,?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    have mem : u.eval z ∈ (g.atFee z).G.edges := by
      rw [arc_list];exact List.mem_map.mpr ⟨_,sub hu,rfl⟩
    have eq := (orig.tight (u.eval x) (List.mem_map.mpr ⟨_,hu,rfl⟩)).2.1
    refine ⟨mem,eq,Rat.le_antisymm (dual.loads _ (List.mem_append_left _ mem)) ?_⟩
    have bound : Along x z (fun y =>
        u.fee.eval y ≤ (amount h.body.trace (crosses u.edge)).eval y) := by
      intro t lo hi
      obtain ⟨hy,_,ok,_⟩ := valid t lo hi
      rw [amount_eval,← fee_ok u hy]
      have same := (ok.tight (u.eval (mix x z t)) (List.mem_map.mpr ⟨_,hu,rfl⟩)).2.2
      rw [← same];exact Rat.le_refl
    have le := close_le x bound
    rw [amount_eval,← fee_ok u nn] at le;exact le
  · intro P closed
    apply orig.closure P
    intro e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    exact closed (u.eval z) (List.mem_map.mpr ⟨_,hu,rfl⟩)
  · simpa only [Draft.eval,History.eval,realize,List.length_map] using orig.size
  · intro b hb
    obtain ⟨⟨c,d⟩,hc,rfl⟩ := List.mem_map.mp hb
    exact nested (c,d.eval x) (realize_mem x hc)

end KMST.Moving
