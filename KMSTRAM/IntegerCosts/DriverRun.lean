import KMSTRAM.CostGrid
import KMSTRAM.IntegerCosts.GridRun
import KMST.IntegerCosts.OnePurchase
import KMSTRAM.PrizeSource

namespace KMST.RAM.Short.GridDriver
open Driver Metric
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [knobs : Tuning]

local instance roundedGrid : CostGrid where
  values i := IntegerCosts.guesses (i.k-1)
  nonnegative _ _ hb := by
    obtain ⟨b,_,rfl⟩ := IntegerCosts.small hb
    exact Rat.natCast_nonneg
  compute := by
    have k : Counter wire datum Instance.k := ⟨quota,nBound.mono Instance.cap⟩
    exact gridRun (k.sub (.const _ _ 1)) inputSpace

open Growth Search PrizeFlow
open Instance (need params body)

variable (oracle : Second.PrizeSolver)

def current (i : Instance) := IntegerCosts.plan oracle i.G i.k

def localAnswer (j : Valid) :=
  Second.candidate Moving.solve oracle (base j) (price j) (goal j)

theorem active_answer (j : Valid) : attempt (current oracle) j.val = some (localAnswer oracle j) := by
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
  have calcRun := Second.handle_eq Moving.solve oracle
    j.val.1.G j.val.1.k (price j) r A
  dsimp only at calcRun
  rw [eq] at calcRun
  unfold attempt
  rw [parts]
  exact calcRun hr

theorem skipped (j : Job) (no : ¬ Active j) : attempt (current oracle) j = none := by
  change (Second.handle Moving.solve oracle j.1.G j.1.k (key j)).1 = _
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

def LocalRun := Fast raw env (fun j => tree (localAnswer oracle j))

def opening (j : Valid) := First.sweep (base j) (price j) (goal j)
theorem first_sweep :
    Fast raw env (fun j => sweepData (First.sweep (base j) (price j) (goal j))) :=
  prepared.sweep fixed_valid price_fast quota_run

theorem unpack : Fast raw env (fun j => .pair (.atom (need (opening j))) (body (opening j))) := by
  refine first_sweep.congr ?_
  intro j
  unfold opening
  cases First.sweep (base j) (price j) (goal j) <;> rfl

abbrev Need := {j : Valid // need (opening j) = 1}
def reqSrc (j : Need) := raw j.val
def reqEnv (j : Need) := env j.val
def pivot (j : Need) := (params (opening j.val)).1
def startSample (j : Need) := (params (opening j.val)).2
def request (j : Need) :=
  Param.point (base j.val) (First.priceLine (price j.val)) (pivot j)

theorem purchase_case (j : Need) :
    opening j.val = .purchase (pivot j) (startSample j) := by
  have ok := j.property
  unfold pivot startSample
  cases eq : opening j.val <;> first | rfl | (rw [eq] at ok;contradiction)

theorem parameters :
    Fast reqSrc reqEnv (fun j => .pair (fraction (pivot j)) (fraction (startSample j))) :=
  (unpack.snd.pull (fun j : Need => j.val)).congr (by intro j;rw [purchase_case];rfl)

theorem job : Problem reqSrc reqEnv request := by
  let ix (j : Need) := j.val
  exact (prepared.pull ix).point (price_fast.priceLine.pull ix)
    (parameters.fst.price (storage.pull ix))

theorem req_valid (j : Need) : (request j).fixed ⊆ (request j).vertices := fixed_valid j.val

theorem req_conn (j : Need) : Connected (request j).G :=
  Metric.closure_connected (R := region j.val.val) j.val.val.1.G
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (base j.val).validRoot)

theorem req_complete (j : Need) : Purchase.Complete (request j).G :=
  Second.complete j.val.val.1.G (region j.val.val)

def PrizeRun := Fast reqSrc reqEnv (fun j => tree (oracle (request j)))

theorem prizeRun : PrizeRun prizeTree := by
  have h : PremiumJob reqSrc reqEnv request := ⟨job,req_valid,req_conn,req_complete⟩
  obtain ⟨N,source⟩ := h.source
  have run := source.execute job
  exact job.output (pop := fun j => (PrizeFlow.execute (request j) policy).1.data)
    run.snd (fun j => (PrizeFlow.execution_record (source.oracle j)).valid)

theorem from_prize (cert : PrizeFlow.Satisfies oracle) (solver : PrizeRun oracle) : LocalRun oracle := by
  unfold LocalRun
  refine (Decides.eq unpack.fst (Fast.const _ _ 1)).casesOn ?_ ?_
  · let ix (j : Need) := j.val
    have sub := prepared.pull ix
    have price := parameters.fst.price sub.space
    have sample := parameters.snd.price sub.space
    have run := sub.buy (fun j => fixed_valid j.val) req_conn req_complete
      (quota_run.pull ix) (price_fast.pull ix) price sample (fun i c h => (cert i c h).1) solver
    refine run.congr ?_
    intro j
    have eq : First.sweep (base j.val) (GridDriver.price j.val) (goal j.val) =
        .purchase (pivot j) (startSample j) := purchase_case j
    rw [localAnswer,Second.candidate,eq]
  · refine (unpack.snd.pull (fun m : {j : Valid // ¬ need (opening j) = 1} => m.val)).congr ?_
    intro m
    have no := m.property
    unfold opening at *
    rw [localAnswer,Second.candidate]
    cases eq : First.sweep (base m.val) (price m.val) (goal m.val) <;>
      first | rfl | (rw [eq] at no;contradiction)

theorem coreFast (cert : PrizeFlow.Satisfies oracle) (solver : PrizeRun oracle) :
    Fast wire datum (fun i => tree (IntegerCosts.core oracle i.G i.k)) := by
  have run := from_prize oracle cert solver
  refine outer (current oracle) (reconstruct (current oracle) (active_fast.casesOn ?_ ?_))
  · unfold LocalRun at run
    refine (run.some (e := tree) (a' := localAnswer oracle)).congr ?_
    intro j
    rw [active_answer oracle j]
  · refine (Fast.fixed _ _ (optional tree none)).congr ?_
    intro j
    rw [skipped oracle _ j.property]

end KMST.RAM.Short.GridDriver
