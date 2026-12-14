import KMST.Second.Search

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The limiting side selected by a Boolean comparison is affordable
at equality too. If the deterministic sizes at the boundary disagree
with the samples, perform that same-graph interpolation first. -/
namespace KMST.Second
open Growth Param Search First

def useFull (i : Input) (B : Rat) (k : Nat) (x : Rat) :=
  decide (threshold explicit B ≤ First.value (point i (line i.price B) x) k)

def pick (i j : Input) (b : Bool) := if b then j else i

def allows (i : Input) (B : Rat) (k : Nat) (z : Rat) (b : Bool) :=
  if b then threshold explicit B ≤ First.value (point i (line i.price B) z) k
  else First.value (point i (line i.price B) z) k ≤ threshold explicit B

variable {i j : Input} {B C x z : Rat} {k : Nat}

theorem selected_eq (i j : Input) (B : Rat) (k : Nat) (x : Rat) :
    selected i j B k x = point (pick i j (useFull i B k x)) (line i.price B) x := by
  simp only [selected,pick,useFull,decide_eq_true_eq];split <;> rfl

structure Side (i j : Input) (B : Rat) (k : Nat) (x z : Rat) : Prop where
  lim : Limiting (pick i j (useFull i B k x)) (line i.price B) x z
  allowed : allows i B k z (useFull i B k x)

theorem side_spec (h : Setup i j B C k) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (rowsOK : weak (system i j B k x) z) : Side i j B k x z := by
  let p := line i.price B
  have nx := Rat.le_trans i.priceNonneg (line_ge h.cap hx)
  have nz := Rat.le_trans i.priceNonneg (line_ge h.cap hz)
  obtain ⟨a,b⟩ := List.forall_mem_append.mp rowsOK
  obtain ⟨old,below,above⟩ := endpoint (i := i) (u := cutoff B) (k := k) nx nz a
  have full := (endpoint (i := j) (u := cutoff B) (k := k) nx nz b).1
  have val (x : Rat) : (cutoff B).eval x = threshold explicit B := eval_constant _ _
  rw [val,val,limit_ordinary h.ordinary old] at below above
  constructor
  · unfold pick;split
    · exact full
    · exact old
  · unfold allows useFull
    split
    · next yes => exact above (of_decide_eq_true yes)
    · next no =>
      have lt := mt (@decide_eq_true (threshold explicit B ≤ First.value (point i p x) k) _) no
      exact below (by unfold p at lt;grind)

structure Resolved (i j : Input) (B : Rat) (k : Nat) (r : Search.Result) (z : Rat) : Prop where
  nn : 0 ≤ z
  cap : z ≤ 1
  low : Side i j B k r.lo z
  high : Side i j B k r.hi z
  small : size (selected i j B k r.lo) < k
  large : k ≤ size (selected i j B k r.hi)

theorem resolve (h : Setup i j B C k) :
    let r := bracket i j B k
    Resolved i j B k r (boundary i j B k r) := by
  intro r
  have inv := h.spec
  obtain ⟨lo,hi,wl,wh,_⟩ := intersect_spec inv
    (system_weak i j B k r.lo) (system_weak i j B k r.hi)
    (system_size h.same B k r.lo) (system_size h.same B k r.hi)
  have nn := Rat.le_trans inv.left lo
  have low : ¬ k ≤ size (selected i j B k r.lo) := of_decide_eq_false inv.low
  exact ⟨nn,Rat.le_trans hi inv.right,side_spec h inv.left nn wl,
    side_spec h (Rat.le_trans inv.left inv.ordered) nn wh,Nat.lt_of_not_ge low,
    of_decide_eq_true inv.high⟩

inductive Action where
  | direct (full : Bool) (low high : Rat)
  | switch

def action (i j : Input) (B : Rat) (k : Nat) (r : Search.Result) (z : Rat) : Action :=
  let l := useFull i B k r.lo
  let h := useFull i B k r.hi
  let p := line i.price B
  if k ≤ size (point (pick i j l) p z) then .direct l r.lo z
  else if size (point (pick i j h) p z) < k then .direct h z r.hi
  else .switch

def Opposite (k a b : Nat) := (a < k ∧ k ≤ b) ∨ (b < k ∧ k ≤ a)

def Correct (i j : Input) (B : Rat) (k : Nat) (z : Rat) : Action → Prop
  | .direct b x y =>
    let p := line i.price B
    let g := pick i j b
    allows i B k z b ∧ Limiting g p x z ∧ Limiting g p y z ∧
      size (point g p x) < k ∧ k ≤ size (point g p y)
  | .switch =>
    let p := line i.price B
    First.value (point i p z) k = threshold explicit B ∧
      Opposite k (size (point i p z)) (size (point j p z))

theorem action_spec {r : Search.Result} (h : Resolved i j B k r z) :
    Correct i j B k z (action i j B k r z) := by
  have low := h.small
  have high := h.large
  rw [selected_eq] at low high
  unfold action
  dsimp only
  split
  · next enough =>
    exact ⟨h.low.allowed,h.low.lim,Limiting.self _ h.low.lim.2.1,low,enough⟩
  split
  · next small =>
    exact ⟨h.high.allowed,Limiting.self _ h.high.lim.2.1,h.high.lim,small,high⟩
  · next small enough =>
    have a := h.low.allowed
    have b := h.high.allowed
    cases l : useFull i B k r.lo <;> cases u : useFull i B k r.hi <;>
      simp [Correct,allows,pick,l,u,Opposite] at a b small enough ⊢ <;> grind

end KMST.Second
