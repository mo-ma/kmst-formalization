import KMSTRAM.RollSpace

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {g : ι → Moving.Segment} {a : ι → Moving.Slot} {d : ι → Moving.Draft}
  {l : ι → List Moving.Slot} {arc : ι → Moving.Arc} {e : ι → Edge}
  {z w : ι → Rat} {b : ι → Search.Result}

open Moving (Segment Draft Slot)

namespace SegmentRun

def laterTests (g : Segment) (x : Rat) (j : Nat) :=
  (Moving.follow g x (2*g.input.G.n-j) (Roll.state g x j)).tests

theorem later_end (g : Segment) (x : Rat) :
    laterTests g x (2*g.input.G.n) = [] := by
  rw [laterTests,Nat.sub_self];rfl

theorem unwind (g : Segment) (x : Rat) {j : Nat} (lt : j < 2*g.input.G.n) :
    let prev := Roll.state g x j
    let here := Moving.checks g prev x
    (if (Moving.winner g prev x).isSome then here ++ laterTests g x (j+1) else here) =
      laterTests g x j := by
  dsimp only [laterTests]
  conv => rhs;rw [show 2*g.input.G.n-j=2*g.input.G.n-(j+1)+1 by omega,Moving.follow]
  rw [Roll.state_succ,Roll.update]
  cases Moving.winner g (Roll.state g x j) x <;> rfl

theorem follow_count (g : Segment) (x : Rat) (n : Nat) (h : Draft) :
    (Moving.follow g x n h).tests.length ≤ n * Moving.allowance g := by
  induction n generalizing h with
  | zero => simp [Moving.follow]
  | succ n ih =>
    rw [Moving.follow,Nat.succ_mul]
    have now := Moving.check_count g h x
    cases Moving.winner g h x with
    | none => exact Nat.le_trans now (Nat.le_add_left _ _)
    | some a =>
      simp only [List.length_append]
      rw [Nat.add_comm (n*Moving.allowance g)]
      exact Nat.add_le_add now (ih _)

def feeLog (n : Nat) (h : Moving.Log) := Data.pair (draftData n h.out) (row form h.tests)

theorem record (r : SegmentRun src x g)
    (sample : Fraction src x t) :
    Fast src x (fun j => feeLog (g j).input.G.n (Moving.record (g j) (t j))) := by
  let ix (l : Rounds g) := l.1
  let prefixState (j : ι) (n : Nat) :=
    Data.pair (x j) (draftData (g j).input.G.n (Roll.state (g j) (t j) n))
  let suffixState (j : ι) (n : Nat) := row form (laterTests (g j) (t j) n)
  have c := r.input.limit
  have stage := r.stage sample
  have init : Fast src x (fun j => prefixState j 0) := (Fast.id _ _).pair (r.input.start.pair (Fast.nil _ _ arcData))
  have arg := Fast.id (fun l : Rounds g => src l.1) (before x g t)
  have step : Fast (fun l : Rounds g => src l.1) (before x g t)
      (fun l => prefixState l.1 (l.2.val+1)) :=
    arg.fst.pair (stage.move.congr (by intro l;rw [Roll.state_succ];rfl))
  have last := c.run.loop c.bound prefixState init step
  have tests := c.run.recurse c.bound prefixState suffixState init step (by
    refine (Fast.nil _ _ form).congr ?_
    intro j
    unfold suffixState
    rw [later_end]) (by
      have both := Fast.id (fun l : Rounds g => src l.1) (fun l =>
        .pair (before x g t l) (suffixState l.1 (l.2.val+1)))
      have head := both.fst.comp stage.checks
      have size : Bound (fun l : Rounds g => src l.1)
          (fun l => (laterTests (g l.1) (t l.1) (l.2.val+1)).length) := by
        refine ((c.bound.mul r.allowance).pull ix).mono ?_
        intro l
        exact Nat.le_trans (follow_count _ _ _ _)
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have all := head.append (stage.checks.len stage.space) both.snd size
      have test := stage.winner.isSome.comp both.fst
      refine (test.branch all head).congr ?_
      intro l
      have eq := congrArg (row form) (unwind (g l.1) (t l.1) l.2.isLt)
      dsimp only [visited,suffixState] at *
      split <;> split at eq <;> first | exact eq | contradiction)
  exact last.snd.pair tests

end SegmentRun
end KMST.RAM
