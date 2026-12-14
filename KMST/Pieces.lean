import KMST.Parameters

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! §7.3. The assignment of hit growth to pieces is supplied by the caller.
This is the actual stable two-pass order, including ties. -/
namespace KMST

def total {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | x :: xs => f x + total f xs

theorem total_append {α : Type} (f : α → Rat) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [List.cons_append, total, ih, Rat.add_assoc]

theorem total_perm {α : Type} (f : α → Rat) {xs ys : List α} (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]
  | swap => simp only [total]; grind
  | trans _ _ ih ih' => exact ih.trans ih'

structure Piece where
  edges : Rat
  link : Rat
  credit : Rat
  deriving Repr

namespace Piece
def bill (x : Piece) := x.edges + x.link
def gain (x : Piece) := x.credit - x.bill / 2
def good (x : Piece) : Bool := decide (0 ≤ x.gain)
def order (xs : List Piece) := xs.filter good ++ xs.filter (fun x => !x.good)

theorem order_perm (xs : List Piece) : (order xs).Perm xs := List.filter_append_perm _ _

theorem gain_eq (xs : List Piece) :
    total gain xs = total credit xs - total bill xs / 2 := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total, ih]; unfold gain; grind

private theorem positives {xs : List Piece} (h : ∀ x ∈ xs, x.good = true) :
    0 ≤ total gain xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have hx : 0 ≤ x.gain := of_decide_eq_true (h x (by simp))
    have := ih (fun y hy => h y (by simp [hy]))
    rw [total]
    grind

private theorem negatives {xs : List Piece} (h : ∀ x ∈ xs, x.good = false) :
    total gain xs ≤ 0 := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have hx : ¬ 0 ≤ x.gain := of_decide_eq_false (h x (by simp))
    have := ih (fun y hy => h y (by simp [hy]))
    rw [total]
    grind

/-- Works for the reverse switch too, since the enabled pieces still form a prefix. -/
theorem prefix_gain {xs pre : List Piece} (h : pre <+: order xs) :
    0 ≤ total gain pre ∨ total gain xs ≤ total gain pre := by
  let pos := xs.filter good
  let neg := xs.filter (fun x => !x.good)
  have hp : pos <+: order xs := List.prefix_append pos neg
  rcases List.prefix_or_prefix_of_prefix h hp with h₁ | ⟨rest, hr⟩
  · left
    exact positives fun _ hx => (List.mem_filter.mp (h₁.mem hx)).2
  · right
    obtain ⟨tail, ht⟩ := h
    have he : rest ++ tail = neg := by
      rw [← hr, List.append_assoc] at ht
      exact List.append_cancel_left ht
    have hn : total gain tail ≤ 0 := by
      apply negatives
      intro x hx
      have hx' : x ∈ neg := he ▸ List.mem_append_right rest hx
      exact (Bool.not_eq_true' _).mp (List.mem_filter.mp hx').2
    rw [← total_perm gain (order_perm xs), ← ht, total_append]
    grind

structure Split (xs : List Piece) (H h rho : Rat) : Prop where
  disjoint : total edges xs ≤ H
  count : ((xs.length : Rat) - 1) * h ≤ H
  small : ∀ x ∈ xs, x.edges ≤ 3 * h
  links : ∀ x ∈ xs, x.link ≤ rho

private theorem bill_sum {xs : List Piece} {rho : Rat} (hl : ∀ x ∈ xs, x.link ≤ rho) :
    total bill xs ≤ total edges xs + (xs.length : Rat) * rho := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih =>
    have hx := hl x (by simp)
    have := ih (fun y hy => hl y (by simp [hy]))
    simp only [total, List.length_cons, Rat.natCast_add, bill]
    grind

theorem Split.bill_bound {xs : List Piece} {H h eta : Rat}
    (s : Split xs H h (eta * h)) (he : 0 ≤ eta) :
    total bill xs ≤ (1 + eta) * H + eta * h := by
  have h₁ := bill_sum s.links
  have h₂ := Rat.mul_le_mul_of_nonneg_left s.count he
  have h₃ := s.disjoint
  grind

theorem Split.moving {xs : List Piece} {H h rho : Rat}
    (s : Split xs H h rho) {x : Piece} (hx : x ∈ xs) : x.bill ≤ 3 * h + rho := by
  have := s.small x hx
  have := s.links x hx
  unfold bill
  grind
end Piece
end KMST
