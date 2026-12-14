import KMST.Growth.Upper
import KMST.Metric.Retain
import KMST.Search
import KMST.Selection

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! First sweep of §7.4 through the bisection stage. Work counts
growth events and attempts to find a removable component. Turning a
bracket into a limiting price is a separate task. -/
namespace KMST.First
open Growth Search

def upper (B : Rat) := 4 * (1 + explicit.eta) * B

def atPrice (i : Input) (z : Rat) : Input :=
  if h : 0 ≤ z then reprice i z h else reprice i 0 Rat.le_refl

theorem price_eq (i : Input) {z : Rat} (nonneg : 0 ≤ z) :
    (atPrice i z).price = z := by rw [atPrice,dif_pos nonneg];rfl

theorem graph_eq (i : Input) (z : Rat) : (atPrice i z).G = i.G := by
  unfold atPrice; split <;> rfl

theorem fixed_eq (i : Input) (z : Rat) : (atPrice i z).fixed = i.fixed := by
  unfold atPrice; split <;> rfl

theorem short_at {i : Input} {tol : Rat} (short : Short i tol) (z : Rat) :
    Short (atPrice i z) tol := by
  unfold Short;rw [graph_eq,fixed_eq]; exact short

def value (i : Input) (k : Nat) := lower i (run i).trace k
def size (i : Input) := (pruned i).vertices.length
def work (i : Input) := (run i).phases.length + (prune i).2

def query (i : Input) (B : Rat) (k : Nat) : Query := fun x =>
  let j := atPrice i (x * upper B)
  (decide (k ≤ size j ∨ threshold explicit B ≤ value j k), work j)

inductive Result where
  | purchase
  | answer (t : Tree)
  | bracket (r : Search.Result)

def first (i : Input) (B : Rat) (k M : Nat) : Result :=
  let z := atPrice i 0
  if threshold explicit B ≤ value z k then .purchase
  else if k ≤ size z then .answer (orderTree (pruned z) z.root)
  else .bracket (bisect (query i B k) (rounds M i.G.n) 0 1)

variable {i : Input} {B C : Rat} {k M : Nat}

theorem cap_above (g : Guess explicit B C) (pos : 0 < C) : rho explicit B < upper B := by
  have h := g.above
  have := g.nonneg
  have := (g.errors parameters_valid).2.1
  unfold upper KMST.h at *
  grind

theorem upper_size (short : Short i (rho explicit B)) (g : Guess explicit B C)
    (pos : 0 < C) : size (atPrice i (upper B)) = i.G.n := by
  have le := cap_above g pos
  have hz := (g.errors parameters_valid).1
  have high : rho explicit B < (atPrice i (upper B)).price := by
    rw [price_eq i (by grind)];exact le
  exact (high_prune (short_at short _) high).2.trans (congrArg Graph.n (graph_eq _ _))

theorem run_work (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) :
    work i ≤ 3 * i.G.n := by
  have := (run_spec i).2.2
  have := (prune_spec conn valid).2
  unfold work
  omega

theorem query_work (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) (B : Rat) (k : Nat)
    (x : Rat) : (query i B k x).2 ≤ 3 * i.G.n := by
  let j := atPrice i (x * upper B)
  have hg : j.G = i.G := graph_eq _ _
  have hf : j.fixed = i.fixed := fixed_eq _ _
  have hc : Connected j.G := hg.symm ▸ conn
  have hv : j.fixed ⊆ j.vertices := by rw [hf,Input.vertices,hg];exact valid
  exact Nat.le_trans (run_work hc hv) (by rw [hg];exact Nat.le_refl _)

theorem direct (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (g : Guess explicit B C) (below : value i k ≤ threshold explicit B)
    (exactOrZero : size i = k ∨ i.price = 0) :
    Witness C (orderTree (pruned i) i.root).cost := by
  have eq : value i (size i) = value i k := by
    rcases exactOrZero with same | free
    · rw [same]
    · simp [value,lower,free,Rat.zero_mul]
  have upperBound : (pruned i).cost ≤ 2 * value i (size i) := ordinary_upper conn valid
  rw [eq] at upperBound
  have cost := (pruned_order conn valid).2.1
  exact .fromRun g (.empty below rfl rfl) (.direct upperBound) (by rw [cost,Rat.add_zero];exact Rat.le_refl)

def Correct (i : Input) (B C : Rat) (k M : Nat) : Result → Prop
  | .purchase => threshold explicit B ≤ value (atPrice i 0) k
  | .answer u => ∃ m, k ≤ m ∧ Feasible i.G m u ∧ Witness C u.cost
  | .bracket r =>
    Search.Invariant (query i B k) (rounds M i.G.n) (3*i.G.n) 0 1 r ∧
    ∀ x y, Boundary (Search.bits M i.G.n) x → Boundary (Search.bits M i.G.n) y →
      (r.lo ≤ x ∧ x ≤ r.hi) → (r.lo ≤ y ∧ y ≤ r.hi) → x = y

theorem first_spec (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (cap : k ≤ i.G.n) (short : Short i (rho explicit B)) (g : Guess explicit B C)
    (pos : 0 < C) (M : Nat) :
    Correct i B C k M (first i B k M) := by
  let z := atPrice i 0
  have hg : z.G = i.G := graph_eq _ _
  have hf : z.fixed = i.fixed := fixed_eq _ _
  have hc : Connected z.G := hg.symm ▸ conn
  have hv : z.fixed ⊆ z.vertices := by rw [hf,Input.vertices,hg]; exact valid
  unfold first
  dsimp only
  split
  · next h => exact h
  · next low =>
    split
    · next large =>
      have ft := (pruned_order hc hv).1
      rw [hg] at ft
      have le : value z k ≤ threshold explicit B := by unfold z;grind
      exact ⟨size z,large,ft,direct hc hv g le (Or.inr (price_eq i Rat.le_refl))⟩
    · next small =>
      have left : (query i B k 0).1 = false := by simp [query,Rat.zero_mul,low,small]
      have right : (query i B k 1).1 = true := by
        simp [query,Rat.one_mul,upper_size short g pos,cap]
      exact locate _ M i.G.n (3*i.G.n) (fun x _ _ => query_work conn valid B k x) left right

def base (H : Graph) (r : Nat) (A : List Nat) (hr : r < H.n) : Input :=
  ⟨H,r,hr,A,0,Rat.le_refl⟩

theorem prepared {H : Graph} {t : Tree} {r : Nat} {A : List Nat}
    (ready : Metric.Ready H k t (rho explicit B) r A) (pos : 0 < t.cost)
    (g : Guess explicit B t.cost) (M : Nat) :
    let i := base H r A (ready.optimal.1.tree.valid _ (ready.fixed List.mem_cons_self))
    Correct i B t.cost k M (first i B k M) := by
  intro i
  have valid : i.fixed ⊆ i.vertices := fun _ h => List.mem_range.mpr
    (ready.optimal.1.tree.valid _ (ready.fixed h))
  exact first_spec ready.connected valid ready.capacity ready.short g pos M

end KMST.First
