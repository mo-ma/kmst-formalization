import KMSTRAM.Unwind

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k : ι → Nat}

def logData (n : Nat) (l : Param.Log) :=
  Data.pair (history n l.out) (row form l.tests)

theorem Problem.start (r : Problem src x i) :
    Fast src x (fun j => history (i j).G.n Param.start) := by
  have col : Fast src x (fun j => labels (i j).G.n _root_.id) :=
    r.vertices.congr (by intro j;simp [labels,Input.vertices])
  exact col.pair (Fast.fixed _ _ (.pair (row (charge 0) [])
    (.pair (row edge []) (row (interval 0) []))))

theorem Problem.record (r : Problem src x i) (price : Fast src x (fun j => form (p j)))
    (sample : Fraction src x t) :
    Fast src x (fun j => logData (i j).G.n (Param.record (i j) (p j) (t j))) := by
  let ix (l : Rounds i) := l.1
  let prefixState (j : ι) (n : Nat) :=
    Data.pair (x j) (history (i j).G.n (prefixRun (i j) (p j) (t j) n))
  let suffixState (j : ι) (n : Nat) := row form (laterTests (i j) (p j) (t j) n)
  have c := r.limit
  have stage := r.stage price sample
  have init : Fast src x (fun j => prefixState j 0) := (Fast.id _ _).pair r.start
  have arg := Fast.id (fun l : Rounds i => src l.1) (before x i p t)
  have step : Fast (fun l : Rounds i => src l.1) (before x i p t)
      (fun l => prefixState l.1 (l.2.val+1)) :=
    arg.fst.pair (stage.move.congr (by intro l;rw [prefix_succ];rfl))
  have last := c.run.loop c.bound prefixState init step
  have tests := c.run.recurse c.bound prefixState suffixState init step (by
    refine (Fast.nil _ _ form).congr ?_
    intro j
    unfold suffixState
    rw [later_end]) (by
      have both := Fast.id (fun l : Rounds i => src l.1) (fun l =>
        .pair (before x i p t l) (suffixState l.1 (l.2.val+1)))
      have head := both.fst.comp stage.checks
      have size : Bound (fun l : Rounds i => src l.1)
          (fun l => (laterTests (i l.1) (p l.1) (t l.1) (l.2.val+1)).length) := by
        refine ((c.bound.mul r.events).pull ix).mono ?_
        intro l
        exact Nat.le_trans (follow_count _ _ _ _ _)
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have all := head.append (stage.checks.len stage.space) both.snd size
      have test := stage.winner.isSome.comp both.fst
      refine (test.branch all head).congr ?_
      intro l
      have eq := congrArg (row form) (unwind (i l.1) (p l.1) (t l.1) l.2.isLt)
      dsimp only [visited,suffixState] at *
      split <;> split at eq <;> first | exact eq | contradiction)
  exact last.snd.pair tests

end KMST.RAM
