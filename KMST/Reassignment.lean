import KMST.Pieces

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! §6.3. The nonroot probability allocation for one old history.
Rows are in decreasing order of entry time. The triangular input records
only uses of later candidates. No later row can consume earlier capacity.
This file proves the numerical part, conditional on that history geometry. -/
namespace KMST.Reassignment

structure Row where
  id : Nat
  cap : Rat
  duration : Rat
  use : Nat → Rat

def Valid (T : Rat) : List Row → Prop
  | [] => True
  | x :: xs =>
    0 ≤ x.cap ∧ 0 < x.duration ∧
    x.duration + total (fun y => x.use y.id) xs = T ∧
    (∀ y ∈ xs, 0 ≤ x.use y.id ∧ x.use y.id ≤ y.cap) ∧ Valid T xs

structure Share where
  id : Nat
  prob : Rat
  cap : Rat
  charged : Rat

def give (q z : Rat) (x : Row) :=
  let p := (x.cap-z) / x.duration
  if q ≤ p then q else p

def allocate : List Row → Rat → (Nat → Rat) → List Share
  | [], _, _ => []
  | x :: xs, q, z =>
    let p := give q (z x.id) x
    ⟨x.id, p, x.cap, z x.id + p * x.duration⟩ ::
      allocate xs (q-p) (fun i => z i + p * x.use i)

theorem give_spec {x : Row} {q z : Rat} (hq : 0 ≤ q)
    (hz : z ≤ x.cap) (hd : 0 < x.duration) :
    let p := give q z x
    0 ≤ p ∧ p ≤ q ∧ z + p*x.duration ≤ x.cap ∧
    (p < q → z + p*x.duration = x.cap) := by
  have eq := Rat.div_mul_cancel (a := x.cap-z) (b := x.duration) (by grind)
  have pos : 0 ≤ (x.cap-z)/x.duration :=
    Rat.le_of_mul_le_mul_right (by grind) hd
  unfold give
  dsimp only
  split
  · next h =>
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
    grind
  · grind

private theorem advance (xs : List Row) (z f : Nat → Rat) (p : Rat) :
    total (fun y => z y.id + p * f y.id) xs =
      total (fun y => z y.id) xs + p * total (fun y => f y.id) xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total]; rw [ih]; grind

structure Spec (T q : Rat) (z : Nat → Rat) (xs : List Row) (ys : List Share) : Prop where
  ids : ys.map Share.id = xs.map Row.id
  safe : ∀ y ∈ ys, 0 ≤ y.prob ∧ 0 ≤ y.charged ∧ y.charged ≤ y.cap
  mass : total Share.prob ys ≤ q
  cost : total Share.charged ys = total (fun y => z y.id) xs + T * total Share.prob ys
  full : total Share.prob ys < q → total Share.charged ys = total Row.cap xs

theorem spec {T q : Rat} {xs : List Row} {z : Nat → Rat}
    (rows : Valid T xs) (hq : 0 ≤ q) (small : q ≤ 1)
    (hz : ∀ y ∈ xs, 0 ≤ z y.id ∧ z y.id ≤ (1-q)*y.cap) :
    Spec T q z xs (allocate xs q z) := by
  induction xs generalizing q z with
  | nil =>
    simp only [allocate]
    constructor <;> simp [total] <;> grind
  | cons x xs ih =>
    obtain ⟨hc, hd, sum, uses, valid⟩ := rows
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp hz
    have upper : z x.id ≤ x.cap := by
      have := Rat.mul_nonneg hq hc
      grind
    let p := give q (z x.id) x
    have h : 0 ≤ p ∧ p ≤ q ∧ z x.id + p*x.duration ≤ x.cap ∧
        (p < q → z x.id + p*x.duration = x.cap) := give_spec hq upper hd
    let z' := fun i => z i + p*x.use i
    have hz' : ∀ y ∈ xs, 0 ≤ z' y.id ∧ z' y.id ≤ (1-(q-p))*y.cap := by
      intro y hy
      obtain ⟨a,b⟩ := uses y hy
      have h₁ := Rat.mul_nonneg h.1 a
      have h₂ := Rat.mul_le_mul_of_nonneg_left b h.1
      have := ht y hy
      unfold z'
      grind
    let ys := allocate xs (q-p) z'
    have recSpec : Spec T (q-p) z' xs ys := ih valid (by grind) (by grind) hz'
    have hcost := recSpec.cost
    unfold z' at hcost
    rw [advance] at hcost
    have hmass := recSpec.mass
    change Spec T q z (x :: xs) (⟨x.id, p, x.cap, z x.id + p*x.duration⟩ :: ys)
    constructor
    · simp only [List.map_cons, recSpec.ids]
    · rw [List.forall_mem_cons]
      have := Rat.mul_nonneg h.1 (Rat.le_of_lt hd)
      exact ⟨⟨h.1, by grind, h.2.2.1⟩, recSpec.safe⟩
    · rw [total]
      change p + total Share.prob ys ≤ q
      grind
    · simp only [total]
      have he := congrArg (p * ·) sum
      grind
    · simp only [total]
      intro less
      have hn : 0 ≤ total Share.prob ys := by
        have aux (us : List Share) (hu : ∀ u ∈ us, 0 ≤ u.prob) :
            0 ≤ total Share.prob us := by
          induction us with
          | nil => exact Rat.le_refl
          | cons u us ih =>
            obtain ⟨a,b⟩ := List.forall_mem_cons.mp hu
            have := ih b
            rw [total]
            grind
        exact aux ys (fun u hu => (recSpec.safe u hu).1)
      have hf := recSpec.full (by grind)
      have sat := h.2.2.2 (by grind)
      grind

def distribution (xs : List Row) := allocate xs 1 (fun _ => 0)

/-- Full mass, one share per candidate, no coordinate increase, and
the exact loss used in the prize comparison. -/
theorem net_loss {T beta D : Rat} {xs : List Row}
    (valid : Valid T xs) (ht : 0 < T) (hb : beta ≤ 1) (hd : 0 ≤ D)
    (capacity : total Row.cap xs = T + (1-beta)*D) :
    let ys := distribution xs
    ys.map Share.id = xs.map Row.id ∧
    (∀ y ∈ ys, 0 ≤ y.prob ∧ 0 ≤ y.charged ∧ y.charged ≤ y.cap) ∧
    total Share.prob ys = 1 ∧
    total Row.cap xs - total Share.charged ys = (1-beta)*D := by
  have h := spec (q := 1) (z := fun _ => 0) valid (by decide) Rat.le_refl
    (by intros; grind)
  have zero (us : List Row) : total (fun _ => 0) us = 0 := by
    induction us with
    | nil => rfl
    | cons _ _ ih => rw [total, ih, Rat.zero_add]
  have cost := h.cost
  rw [zero] at cost
  have mass : total Share.prob (distribution xs) = 1 := by
    unfold distribution
    have hu := h.mass
    by_cases hn : total Share.prob (allocate xs 1 (fun _ => 0)) < 1
    · have := h.full hn
      have := Rat.mul_nonneg (show 0 ≤ 1-beta by grind) hd
      have := Rat.mul_lt_mul_of_pos_left hn ht
      grind
    · grind
  refine ⟨h.ids, h.safe, mass, ?_⟩
  unfold distribution at *
  rw [mass] at cost
  grind

def lossOn (inside : Nat → Bool) (s : Share) : Rat :=
  if inside s.id then s.cap - s.charged else 0

private theorem sum_caps (xs : List Row) (q : Rat) (z : Nat → Rat) :
    total Share.cap (allocate xs q z) = total Row.cap xs := by
  induction xs generalizing q z with
  | nil => rfl
  | cons x xs ih => simp only [allocate, total, ih]

private theorem partial_loss (ys : List Share) (inside : Nat → Bool)
    (safe : ∀ y ∈ ys, y.charged ≤ y.cap) :
    total (lossOn inside) ys ≤ total Share.cap ys - total Share.charged ys := by
  induction ys with
  | nil => simp only [total]; grind
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.forall_mem_cons.mp safe
    have := ih ht
    simp only [total]
    unfold lossOn at *
    split <;> grind

theorem loss_on_comparator {T beta D : Rat} {xs : List Row}
    (valid : Valid T xs) (ht : 0 < T) (hb : beta ≤ 1) (hd : 0 ≤ D)
    (capacity : total Row.cap xs = T + (1-beta)*D) (inside : Nat → Bool) :
    total (lossOn inside) (distribution xs) ≤ (1-beta)*D := by
  obtain ⟨_, safe, _, loss⟩ := net_loss valid ht hb hd capacity
  have h := partial_loss (distribution xs) inside (fun y hy => (safe y hy).2.2)
  unfold distribution at *
  rw [sum_caps, loss] at h
  exact h

theorem root_loss (D incoming beta : Rat) :
    D + incoming = (1-beta)*D + (incoming + beta*D) := by grind

end KMST.Reassignment
