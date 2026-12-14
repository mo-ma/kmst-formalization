import KMST.Second.One
import KMST.Driver

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A concrete guess handler and its connection to the original-graph
approximation. Machine charges remain explicit parameters. Correctness
alone supplies no bound on the cost of evaluating the handler. -/
namespace KMST.Second
open Growth Driver First

def handle (solve : Solver) (prize : PrizeSolver) (G : Graph) (k : Nat) :
    Key → Option Tree × Bool
  | (_,[]) => (none,false)
  | (B,r::A) =>
    let R := regionOf G (B,r::A)
    let H := Metric.closure G R
    let v := Metric.code R r
    if valid : v < H.n then
      let i := base H v (A.map (Metric.code R)) valid
      match sweep i B k with
      | .answer t => (some t,false)
      | .purchase z x => (some (buy solve prize i B k z x),true)
    else (none,false)

def plan (solve : Solver) (prize : PrizeSolver) (G : Graph) (k initial : Nat)
    (cost : Key → Nat) : Plan :=
  ⟨initial,fun a =>
    let pair := handle solve prize G k a
    ⟨pair.1,pair.2,cost a⟩⟩

variable {solve : Solver} {prize : PrizeSolver} {G : Graph} {k : Nat}

theorem handle_eq (solve : Solver) (prize : PrizeSolver) (G : Graph) (k : Nat)
    (B : Rat) (r : Nat) (A : List Nat) :
    let R := regionOf G (B,r::A)
    let H := Metric.closure G R
    let v := Metric.code R r
    ∀ hr : v < H.n, (handle solve prize G k (B,r::A)).1 =
      some (candidate solve prize (base H v (A.map (Metric.code R)) hr) B k) := by
  dsimp only
  intro hr
  simp only [handle,dif_pos hr,candidate]
  split <;> rename_i eq <;> rw [eq] <;> rfl

theorem complete (G : Graph) (R : List Nat) : Purchase.Complete (Metric.closure G R) := by
  intro u hu v hv
  exact ⟨_,Metric.link_mem G hu hv,rfl,rfl⟩

theorem plan_correct (solver : Moves solve) (wins : Wins prize) (G : Graph)
    (k initial : Nat) (cost : Key → Nat) :
    Driver.Correct (plan solve prize G k initial cost) G k limit := by
  refine ⟨Nat.le_refl _,?_⟩
  intro conn B r A small room R H t ready pos g
  let hr := ready.optimal.1.tree.valid _ (ready.fixed List.mem_cons_self)
  let i := base H (Metric.code R r) (A.map (Metric.code R)) hr
  obtain ⟨m,cap,tree,wit⟩ := candidate_spec (i := i) solver wins ready (complete G R) g pos
  exact ⟨_,m,handle_eq _ _ G k B r A hr,cap,tree,wit⟩

theorem approximation (solver : Moves solve) (wins : Wins prize)
    (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) (initial : Nat) (cost : Key → Nat) :
    Approx G k ((plan solve prize G k initial cost).answer G k
      (keys G.n (bits (G.encode k)) limit)) :=
  Plan.approx conn pos cap (plan_correct solver wins G k initial cost)

end KMST.Second
