import KMST.Moving.Clock

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Moving
open Growth Search Param

structure Log where
  out : Draft
  tests : List Form

def follow (g : Segment) (x : Rat) : Nat → Draft → Log
  | 0,h => ⟨h,[]⟩
  | n+1,h =>
    match winner g h x with
    | none => ⟨h,checks g h x⟩
    | some a =>
      let tail := follow g x n (advance g x h a)
      ⟨tail.out,checks g h x ++ tail.tests⟩

def record (g : Segment) (x : Rat) := follow g x (2*g.input.G.n) init

def Limit (g : Segment) (x z : Rat) :=
  0 ≤ x ∧ 0 ≤ z ∧ weak (rows x (record g x).tests) z

def history (g : Segment) (x z : Rat) := (record g x).out.eval z

variable {g : Segment} {h : Draft} {x y z : Rat} {a : Slot}

theorem replay_step (stable : Stable (checks g h x) x y) :
    crew g x h = crew g y h ∧ winner g h x = winner g h y ∧
    ∀ a ∈ slots g, Same ((slackLine g h a).eval x) ((slackLine g h a).eval y) := by
  obtain ⟨old,more⟩ := stable_append.mp stable
  obtain ⟨slacks,order⟩ := stable_append.mp more
  have gaps := (stable_append.mp old).1
  have same : crew g x h = crew g y h :=
    leaders_eq (constant_price g x) (constant_price g y) gaps
  have line (a : Slot) (ha : a ∈ slots g) :
      Same ((slackLine g h a).eval x) ((slackLine g h a).eval y) :=
    slacks _ (List.mem_map.mpr ⟨_,ha,rfl⟩)
  refine ⟨same,?_,line⟩
  have eq (ls : List Nat) : proposals g h x ls = proposals g h y ls := by
    have pending : (slots g).filter (keep g h x) = (slots g).filter (keep g h y) := by
      apply List.filter_congr
      intro a ha
      cases a with
      | edge => rfl
      | payer v =>
        have hv : v ∈ g.input.vertices := by simpa [slots] using ha
        have iff := payer_iff (constant_price g x) (constant_price g y) gaps hv
        have cx : point g.input g.price x = g.input := by
          simp [point,Segment.price,g.input.priceNonneg]
        have cy : point g.input g.price y = g.input := by
          simp [point,Segment.price,g.input.priceNonneg]
        rw [cx,cy] at iff
        change decide (v ∉ g.input.fixed ∧ mass (h.body.eval x).trace (owner g.input v) <
          g.input.price) = decide (v ∉ g.input.fixed ∧ mass (h.body.eval y).trace
          (owner g.input v) < g.input.price)
        simp only [iff]
    rw [proposals,proposals,← pending]
    apply List.filter_congr
    intro a ha
    simp only [armed,(line a (List.mem_filter.mp ha).1).2]
  rw [winner,winner,← same,← eq]
  exact pick_same order

theorem duration (stable : Stable (checks g h x) x y) (hit : winner g h x = some a)
    (prev : Durations h.body x y) : Durations (advance g x h a).body x y := by
  have eq := (replay_step stable).2.2 a (selected hit)
  refine List.forall_mem_cons.mpr ⟨?_,prev⟩
  change Same ((waitLine g h (crew g x h) a).eval x) ((waitLine g h (crew g x h) a).eval y)
  unfold waitLine;split
  · rw [eval_half,eval_half];exact eq.half
  · exact eq

theorem replay (n : Nat) (nn : 0 ≤ y) (stable : Stable (follow g x n h).tests x y)
    (prev : Durations h.body x y) :
    (follow g x n h).out.eval y = iterate (g.atFee y) n (h.eval y) ∧
      Durations (follow g x n h).out.body x y := by
  induction n generalizing h with
  | zero => exact ⟨rfl,prev⟩
  | succ n ih =>
    rw [follow] at stable ⊢
    rw [iterate,next_eq _ _ nn]
    cases eq : winner g h x with
    | none =>
      rw [eq] at stable
      have localS : Stable (checks g h x) x y := stable
      rw [← (replay_step localS).2.1,eq]
      exact ⟨rfl,prev⟩
    | some a =>
      rw [eq] at stable
      obtain ⟨here,later⟩ := stable_append.mp stable
      have same := replay_step (g := g) (h := h) here
      rw [← same.2.1,eq,← same.1]
      obtain ⟨fin,times⟩ := ih later (duration here eq prev)
      rw [advance_eval a same.1] at fin
      exact ⟨fin,times⟩

theorem sample (g : Segment) (nn : 0 ≤ x) : history g x x = run (g.atFee x) :=
  (replay (g := g) (x := x) (h := init) _ nn (fun _ _ => Same.refl _) (by intro _ e;contradiction)).1

theorem Limit.reproduce (lim : Limit g x z) {t : Rat} (lo : 0 < t) (hi : t ≤ 1) :
    let y := mix x z t
    history g x y = run (g.atFee y) ∧ Durations (record g x).out.body x y := by
  have nn : 0 ≤ mix x z t := by
    unfold mix
    have := Rat.mul_nonneg (show 0 ≤ 1-t by grind) lim.2.1
    have := Rat.mul_nonneg (Rat.le_of_lt lo) lim.1
    grind
  exact replay _ nn (replay_signs lim.2.2 lo hi) (by intro _ e;contradiction)

end KMST.Moving
