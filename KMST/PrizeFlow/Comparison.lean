import KMST.PrizeFlow.Budget
import KMST.Second.One

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.PrizeFlow
open Growth Support

/-- The old and premium algorithms use different nonnegative multiples of
the same ordinary ownership weights. -/
class PrizeScale where
  coeff : Rat
  nn : 0 ≤ coeff

instance baseScale [Tuning] : PrizeScale :=
  ⟨1-explicit.eta,by have := parameters_valid.small;grind⟩

variable [prices : PrizeScale]

def prize (i : Input) (v : Nat) :=
  prices.coeff * mass (run i).trace (owner i v)

theorem assigned_eq (i : Input) (t : Trace) {us : List Nat} (nd : us.Nodup) :
    total (fun v => mass t (owner i v)) us = mass t (assigned i us) := by
  induction t with
  | nil => exact total_zero (fun _ _ => rfl)
  | cons x t ih =>
    obtain ⟨s,d⟩ := x
    simp only [mass_cons,total_add,paid_once i s d us nd,ih,assigned]
    rfl

theorem prize_eq (i : Input) {us : List Nat} (nd : us.Nodup) :
    total (prize i) us = prices.coeff * mass (run i).trace (assigned i us) := by
  unfold prize;rw [total_mul,assigned_eq i _ nd]

theorem prize_nn (i : Input) (v : Nat) : 0 ≤ prize i v :=
  Rat.mul_nonneg prices.nn
    (mass_nonneg (run_spec i).1.dual.positive _)

theorem prize_root (i : Input) : prize i i.root = 0 := by
  have eq : mass (run i).trace (owner i i.root) = 0 := by
    apply total_zero
    intro a _
    simp only [term,owner,nonroot]
    split
    · rename_i hit
      have own : a.1.owner = i.root := eq_of_beq (Bool.and_eq_true_iff.mp hit).2
      have h := a.1.own
      rw [own] at h
      simp [h] at hit
    · rfl
  rw [prize,eq,Rat.mul_zero]

def Complete (i : Input) (s : Cash) := ∀ v ∈ i.vertices, s.color v = i.root
def Bounded (i : Input) (t : Trace) := ∀ e ∈ i.G.oriented, mass t (crosses e) ≤ e.weight

variable {i : Input} {t : Trace} {O : Tree} {a : Budget} {p : Nat → Rat} {beta : Rat}

theorem bounded_comparison (nn : Nonneg t) (cap : Bounded i t)
    (tree : Builds i.G O.vertices O.edges) (root : i.root ∈ O.vertices) :
    mass t (meets i O.vertices) ≤ O.cost := by
  have covered : mass t (meets i O.vertices) ≤ total (fun e => mass t (crosses e)) O.edges := by
    apply mass_cover nn _ crosses
    intro x _ hx
    obtain ⟨nr,hm⟩ := Bool.and_eq_true_iff.mp hx
    obtain ⟨v,hv,hside⟩ := List.any_eq_true.mp hm
    have zero : x.1.side i.root = false := by simpa [nonroot] using nr
    obtain ⟨e,he,hne⟩ := tree.crossing (S := x.1.side) hv root (by simp [zero,hside])
    exact ⟨e,he,decide_eq_true hne⟩
  have nn' : 0 ≤ total (fun e => e.weight - mass t (crosses e)) O.edges := by
    apply total_nonneg
    intro e he;have := cap _ (tree.in_graph he);grind
  rw [total_sub] at nn'
  unfold Tree.cost
  grind

theorem Regular.no_funds {s : Cash} (ok : Regular i s) (done : Complete i s)
    (us : List Nat) : available i s us = 0 := by
  apply total_zero
  intro v hv
  split
  · by_cases eq : v = i.root
    · rw [eq];exact ok.empty
    · exact ok.stored _ (by rw [done _ hv];exact Ne.symm eq)
  · rfl

theorem Budget.Sound.spent (ok : Budget.Sound i p beta a)
    (cap : Bounded i a.trace) (done : Complete i a.cash)
    (tree : Builds i.G O.vertices O.edges) (root : i.root ∈ O.vertices) :
    total p O.vertices - a.locked + beta * a.drops O.vertices ≤ O.cost := by
  have h := ok.lower O.vertices tree.distinct (fun _ hv => List.mem_range.mpr (tree.valid _ hv))
  rw [ok.regular.no_funds done] at h
  have := bounded_comparison (O := O) ok.positive cap tree root
  grind

theorem Budget.Sound.ledger {α : Type} {xs : List (Weight α)} {f : α → Rat}
    (ok : Budget.Sound i (prize i) explicit.beta a)
    (cap : Bounded i a.trace) (done : Complete i a.cash)
    (tree : Builds i.G O.vertices O.edges) (root : i.root ∈ O.vertices)
    (book : Book explicit (total (prize i) O.vertices) a.locked (a.drops O.vertices) xs f)
    (negative : ∀ d ∈ xs, explicit.gamma * f d.item ≤ O.cost) :
    Nonempty (Accounts.Ledger explicit a.locked O.cost
      (prices.coeff * mass (run i).trace (assigned i O.vertices))) := by
  rw [← prize_eq i tree.distinct]
  exact book.finish (ok.spent (O := O) cap done tree root) negative

end KMST.PrizeFlow
