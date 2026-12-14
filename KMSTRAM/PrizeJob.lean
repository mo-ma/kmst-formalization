import KMSTRAM.Buy

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM.Instance
open Growth Search
set_option autoImplicit false

def opening (j : Valid) := First.sweep (base j) (price j) (goal j)
def need : First.Sweep → Nat
  | .answer _ => 0
  | .purchase .. => 1
def params : First.Sweep → Rat × Rat
  | .answer _ => (0,0)
  | .purchase z x => (z,x)
def body : First.Sweep → Data
  | .answer a => tree a
  | .purchase z x => .pair (fraction z) (fraction x)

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

def PrizeRun := Fast reqSrc reqEnv (fun j => tree (prizeTree (request j)))

theorem from_prize (solver : PrizeRun) : Realized := by
  apply from_local
  unfold LocalRun
  refine (Decides.eq unpack.fst (Fast.const _ _ 1)).casesOn ?_ ?_
  · let ix (j : Need) := j.val
    have sub := prepared.pull ix
    have price := parameters.fst.price sub.space
    have sample := parameters.snd.price sub.space
    have run := sub.buy (fun j => fixed_valid j.val) req_conn req_complete
      (quota_run.pull ix) (price_fast.pull ix) price sample (fun _ => prize_builds) solver
    refine run.congr ?_
    intro j
    have eq : First.sweep (base j.val) (Instance.price j.val) (goal j.val) =
        .purchase (pivot j) (startSample j) := purchase_case j
    rw [localAnswer,Second.candidate,eq]
    rfl
  · refine (unpack.snd.pull (fun m : {j : Valid // ¬ need (opening j) = 1} => m.val)).congr ?_
    intro m
    have no := m.property
    unfold opening at *
    rw [localAnswer,Second.candidate]
    cases eq : First.sweep (base m.val) (price m.val) (goal m.val) <;>
      first | rfl | (rw [eq] at no;contradiction)

end KMST.RAM.Instance
