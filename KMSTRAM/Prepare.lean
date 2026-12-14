import KMSTRAM.Position

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Metric Driver Growth
set_option autoImplicit false

def problem (a : Input) :=
  Data.pair (graph a.G) (.pair (.atom a.root) (.pair (row Data.atom a.required) (fraction a.price)))

namespace Instance

def root (j : Job) := (key j).2.headD 0
def localRoot (j : Job) := code (region j) (root j)
def required (j : Job) := (key j).2.tail.map (code (region j))
def Active (j : Job) := 0 < (key j).2.length ∧ localRoot j < (localGraph j).n
abbrev Valid := Subtype Active
def base (j : Valid) := First.base (localGraph j.val) (localRoot j.val)
  (required j.val) j.property.2

theorem root_fast : Fast src jobInput (fun j => .atom (localRoot j)) :=
  jobRegion.idxOf (jobKey.snd.firstD (jobKey.snd.len jobSpace)) (jobRegion.len jobSpace)

theorem active_fast : Decides src jobInput Active :=
  (Decides.lt (Fast.const _ _ 0) jobKey.snd.length).and (Decides.lt root_fast local_graph.fst)

def raw (j : Valid) := src j.val
def env (j : Valid) := jobInput j.val
def price (j : Valid) := (key j.val).1
def goal (j : Valid) := j.val.1.k

theorem storage : Space raw env := jobSpace.pull (fun j : Valid => j.val)
theorem start_graph : GraphSize raw (fun j => (base j).G) :=
  local_size.pull (fun j : Valid => j.val)

theorem problem_fast : Fast raw env (fun j => problem (base j)) := by
  let ix (j : Valid) := j.val
  have req := jobRegion.codes jobKey.snd.tail jobSpace
  exact (local_graph.pull ix).pair ((root_fast.pull ix).pair
    ((req.pull ix).pair (Fast.fixed _ _ (fraction 0))))

theorem price_fast : Fraction raw env price :=
  (jobKey.fst.price jobSpace).pull (fun j : Valid => j.val)

theorem goal_fast : Fast raw env (fun j => .atom (goal j)) :=
  jobQuota.pull (fun j : Valid => j.val)

theorem goal_bound : Bound raw goal := jobBound.pull (fun j : Valid => j.val)

def localAnswer (j : Valid) :=
  Second.candidate Moving.solve (PrizeFlow.solve Test.metricTest) (base j) (price j) (goal j)

theorem active_answer (j : Valid) : attempt actual j.val = some (localAnswer j) := by
  have nonempty : (key j.val).2 ≠ [] := List.ne_nil_iff_length_pos.mpr j.property.1
  have parts : key j.val = (price j,root j.val :: (key j.val).2.tail) := by
    unfold price root
    cases h : (key j.val).2 with
    | nil => contradiction
    | cons a l => exact Prod.ext rfl h
  let R := region j.val
  let r := root j.val
  let A := (key j.val).2.tail
  have eq : regionOf j.val.1.G (price j,r::A) = R :=
    congrArg (regionOf j.val.1.G) parts.symm
  have hr : code R r < (Metric.closure j.val.1.G R).n := j.property.2
  have calcRun := Second.handle_eq Moving.solve (PrizeFlow.solve Test.metricTest)
    j.val.1.G j.val.1.k (price j) r A
  dsimp only at calcRun
  rw [eq] at calcRun
  unfold attempt
  rw [parts]
  exact calcRun hr

theorem skipped (j : Job) (no : ¬ Active j) : attempt actual j = none := by
  change (Second.handle Moving.solve (PrizeFlow.solve Test.metricTest) j.1.G j.1.k (key j)).1 = _
  unfold Active localRoot localGraph region root at no
  cases h : key j with
  | mk B l =>
    rw [h] at no
    cases l with
    | nil => rfl
    | cons r A =>
      have invalid : ¬ code (regionOf j.1.G (B,r::A)) r <
          (Metric.closure j.1.G (regionOf j.1.G (B,r::A))).n :=
        fun valid => no ⟨by simp,valid⟩
      simp only [Second.handle,dif_neg invalid]

def LocalRun := Fast raw env (fun j => tree (localAnswer j))

theorem from_local (run : LocalRun) : Realized := by
  refine from_handler (active_fast.casesOn ?_ ?_)
  · unfold LocalRun at run
    refine (run.some (e := tree) (a' := localAnswer)).congr ?_
    intro j
    rw [active_answer j]
  · refine (Fast.fixed _ _ (optional tree none)).congr ?_
    intro j
    rw [skipped _ j.property]

end Instance
end KMST.RAM
