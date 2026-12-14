import KMST.Prize
import KMST.Reassignment

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! §6.5. Aggregate losses on a fixed comparator across histories
and updates. The distribution may change completely between updates. -/
namespace KMST.Accounts

structure Value where
  mass : Rat
  amount : Rat
  nonneg : 0 ≤ mass

def expected (xs : List Value) := total (fun x => x.mass * x.amount) xs

private theorem average_aux {xs : List Value} {a b : Rat}
    (h : ∀ x ∈ xs, a * x.amount ≤ b) :
    a * expected xs ≤ total Value.mass xs * b := by
  induction xs with
  | nil => simp only [expected, total]; grind
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    have h₁ := Rat.mul_le_mul_of_nonneg_left hx x.nonneg
    have h₂ := ih ht
    unfold expected at *
    simp only [total]
    grind

theorem average {xs : List Value} {a b : Rat}
    (one : total Value.mass xs = 1) (h : ∀ x ∈ xs, a * x.amount ≤ b) :
    a * expected xs ≤ b := by
  have := average_aux h
  rwa [one, Rat.one_mul] at this

/-- D is zero for operations missing O. The frozen amount includes
the bonus at a root operation. Loss is recorded conditionally per row. -/
structure Update (p : Parameters) where
  D : Rat
  frozen : Rat
  losses : List Value
  norm : total Value.mass losses = 1
  row : ∀ v ∈ losses, v.amount ≤ (1-p.beta)*D + frozen

/-- Build the conditional bound for the nonroot step from the actual
greedy reassignment. 'inside' indicates the vertices in the comparator. -/
theorem nonroot_row {p : Parameters} (v : p.Valid)
    {T D : Rat} {xs : List Reassignment.Row} (rows : Reassignment.Valid T xs)
    (ht : 0 < T) (hd : 0 ≤ D)
    (capacity : total Reassignment.Row.cap xs = T + (1-p.beta)*D)
    (inside : Nat → Bool) :
    total (Reassignment.lossOn inside) (Reassignment.distribution xs) ≤ (1-p.beta)*D + 0 := by
  rw [Rat.add_zero]
  exact Reassignment.loss_on_comparator rows ht v.beta_bounds.2 hd capacity inside

variable {p : Parameters}

theorem cumulative (us : List (Update p)) :
    total (fun u => expected u.losses) us ≤
      (1-p.beta) * total Update.D us + total Update.frozen us := by
  induction us with
  | nil => simp only [total]; grind
  | cons u us ih =>
    have h := average (a := 1) (b := (1-p.beta)*u.D + u.frozen) u.norm
      (fun x hx => by rw [Rat.one_mul]; exact u.row x hx)
    simp only [total]
    grind

/-- The growth algorithm still has to establish the spending bound,
the account conservation identity and the negative tests at termination. -/
structure Ledger (p : Parameters) (U C pO : Rat) where
  events : List (Update p)
  finalRows : List Value
  totalFrozen : total Update.frozen events = U
  finalNorm : total Value.mass finalRows = 1
  spent : pO - U + p.beta * total Update.D events ≤ C
  balance : pO - expected finalRows = total (fun u => expected u.losses) events
  tests : ∀ x ∈ finalRows, p.gamma * x.amount ≤ C

def Ledger.comparison {U C pO : Rat} (l : Ledger p U C pO) : Comparison p U C pO where
  D := total Update.D l.events
  expected := expected l.finalRows
  extra := l.spent
  accounts := by
    have := l.balance
    have := l.totalFrozen
    have := cumulative l.events
    grind
  negative := average l.finalNorm l.tests

end KMST.Accounts
