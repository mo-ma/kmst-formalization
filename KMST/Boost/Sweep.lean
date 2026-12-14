import KMST.Boost.Pairing

/-! A second price search on a closed interval. The upper endpoint U
may be either the high price or the computed exchange price. -/
namespace KMST.Boost.Sweep
open Search Growth Param First
set_option autoImplicit false
local instance : Tuning := numerical

def line (mu U : Rat) : Form := ⟨mu,U-mu⟩
def cutoff (B : Rat) := Form.constant (Boost.threshold B)

theorem line_ge {mu U x : Rat} (cap : mu ≤ U) (nn : 0 ≤ x) : mu ≤ (line mu U).eval x := by
  have := Rat.mul_nonneg (show 0 ≤ U - mu by grind) nn
  simp only [line,Form.eval];grind

def selected (i j : Input) (B U : Rat) (k : Nat) (x : Rat) :=
  let p := line i.price U
  let a := point i p x
  if Boost.threshold B ≤ First.value a k then point j p x else a

def ask (i j : Input) (B U : Rat) (k : Nat) : Search.Query := fun x =>
  let p := line i.price U
  (decide (k ≤ size (selected i j B U k x)),work (point i p x) + work (point j p x))

def prec (i j : Input) (B U : Rat) :=
  let p := line i.price U
  precision i p (cutoff B) + precision j p (cutoff B)

def system (i j : Input) (B U : Rat) (k : Nat) (x : Rat) :=
  let p := line i.price U
  rows x (tests i p (cutoff B) k x) ++ rows x (tests j p (cutoff B) k x)

def bracket (i j : Input) (B U : Rat) (k : Nat) :=
  bisect (ask i j B U k) (Search.rounds (prec i j B U) i.G.n) 0 1

def boundary (i j : Input) (B U : Rat) (k : Nat) (r : Search.Result) :=
  (intersect r (system i j B U k r.hi)).1

variable {i j : Input} {B U x z : Rat} {k : Nat} {r : Search.Result}

theorem system_size (same : j.G.n = i.G.n) (B U : Rat) (k : Nat) (x : Rat) :
    ∀ f ∈ system i j B U k x, f.Sized (Search.bits (prec i j B U) i.G.n) := by
  intro f hf
  let p := line i.price U
  rcases List.mem_append.mp hf with left|right
  · exact Second.widen (tests_sized (input_room i p (cutoff B)) k x _ left) (Nat.le_add_right _ _)
  · have sz := tests_sized (input_room j p (cutoff B)) k x _ right
    rw [same] at sz
    exact Second.widen sz (Nat.le_add_left _ _)

theorem system_weak (i j : Input) (B U : Rat) (k : Nat) (x : Rat) :
    weak (system i j B U k x) x :=
  List.forall_mem_append.mpr ⟨constraints _ _,constraints _ _⟩

structure Plan (i j : Input) (B U : Rat) (k : Nat) : Prop where
  same : j.G.n = i.G.n
  ordinary : Connected i.G
  bought : Connected j.G
  old : i.fixed ⊆ i.vertices
  new : j.fixed ⊆ j.vertices
  cap : i.price ≤ U
  small : size (selected i j B U k 0) < k
  big : k ≤ size (selected i j B U k 1)

theorem Plan.spec (h : Plan i j B U k) :
    Search.Invariant (ask i j B U k) (Search.rounds (prec i j B U) i.G.n) (6*i.G.n) 0 1
      (bracket i j B U k) := by
  apply (locate _ _ _ _ ?_ ?_ ?_).1
  · intro x _ _
    let p := line i.price U
    have a : work (point i p x) ≤ 3*i.G.n :=
      run_work (i := point i p x) h.ordinary h.old
    have b : work (point j p x) ≤ 3*j.G.n :=
      run_work (i := point j p x) h.bought h.new
    rw [h.same] at b
    exact Nat.le_trans (Nat.add_le_add a b) (by omega)
  · exact decide_eq_false (Nat.not_le.mpr h.small)
  · exact decide_eq_true h.big

def useFull (i : Input) (B U : Rat) (k : Nat) (x : Rat) :=
  decide (Boost.threshold B ≤ First.value (point i (line i.price U) x) k)

def allows (i : Input) (B U : Rat) (k : Nat) (z : Rat) (b : Bool) :=
  if b then Boost.threshold B ≤ First.value (point i (line i.price U) z) k
  else First.value (point i (line i.price U) z) k ≤ Boost.threshold B

theorem selected_eq (i j : Input) (B U : Rat) (k : Nat) (x : Rat) :
    selected i j B U k x = point (Second.pick i j (useFull i B U k x)) (line i.price U) x := by
  simp only [selected,Second.pick,useFull,decide_eq_true_eq];split <;> rfl

structure Side (i j : Input) (B U : Rat) (k : Nat) (x z : Rat) : Prop where
  lim : Limiting (Second.pick i j (useFull i B U k x)) (line i.price U) x z
  allowed : allows i B U k z (useFull i B U k x)

theorem side_spec (h : Plan i j B U k) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (rowsOK : weak (system i j B U k x) z) : Side i j B U k x z := by
  let p := line i.price U
  have nx := Rat.le_trans i.priceNonneg (line_ge h.cap hx)
  have nz := Rat.le_trans i.priceNonneg (line_ge h.cap hz)
  obtain ⟨a,b⟩ := List.forall_mem_append.mp rowsOK
  obtain ⟨old,below,above⟩ := endpoint (i := i) (u := cutoff B) (k := k) nx nz a
  have full := (endpoint (i := j) (u := cutoff B) (k := k) nx nz b).1
  have val (x : Rat) : (cutoff B).eval x = Boost.threshold B := eval_constant _ _
  rw [val,val,limit_ordinary h.ordinary old] at below above
  constructor
  · unfold Second.pick;split
    · exact full
    · exact old
  · unfold allows useFull
    split
    · next yes => exact above (of_decide_eq_true yes)
    · next no =>
      have lt := mt (@decide_eq_true (Boost.threshold B ≤ First.value (point i p x) k) _) no
      exact below (by unfold p at lt;grind)

structure Resolved (i j : Input) (B U : Rat) (k : Nat) (r : Search.Result) (z : Rat) : Prop where
  nn : 0 ≤ z
  cap : z ≤ 1
  low : Side i j B U k r.lo z
  high : Side i j B U k r.hi z
  small : size (selected i j B U k r.lo) < k
  large : k ≤ size (selected i j B U k r.hi)

theorem resolve (h : Plan i j B U k) :
    let r := bracket i j B U k
    Resolved i j B U k r (boundary i j B U k r) := by
  intro r
  have inv := h.spec
  obtain ⟨lo,hi,wl,wh,_⟩ := intersect_spec inv
    (system_weak i j B U k r.lo) (system_weak i j B U k r.hi)
    (system_size h.same B U k r.lo) (system_size h.same B U k r.hi)
  have nn := Rat.le_trans inv.left lo
  have low : ¬ k ≤ size (selected i j B U k r.lo) := of_decide_eq_false inv.low
  exact ⟨nn,Rat.le_trans hi inv.right,side_spec h inv.left nn wl,
    side_spec h (Rat.le_trans inv.left inv.ordered) nn wh,Nat.lt_of_not_ge low,
    of_decide_eq_true inv.high⟩

def action (i j : Input) (B U : Rat) (k : Nat) (r : Search.Result) (z : Rat) : Second.Action :=
  let l := useFull i B U k r.lo
  let h := useFull i B U k r.hi
  let p := line i.price U
  if k ≤ size (point (Second.pick i j l) p z) then .direct l r.lo z
  else if size (point (Second.pick i j h) p z) < k then .direct h z r.hi
  else .switch

def Correct (i j : Input) (B U : Rat) (k : Nat) (z : Rat) : Second.Action → Prop
  | .direct b x y =>
    let p := line i.price U
    let g := Second.pick i j b
    allows i B U k z b ∧ Limiting g p x z ∧ Limiting g p y z ∧
      size (point g p x) < k ∧ k ≤ size (point g p y)
  | .switch =>
    let p := line i.price U
    First.value (point i p z) k = Boost.threshold B ∧
      Second.Opposite k (size (point i p z)) (size (point j p z))

theorem action_spec {r : Search.Result} (h : Resolved i j B U k r z) :
    Correct i j B U k z (action i j B U k r z) := by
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
    cases l : useFull i B U k r.lo <;> cases u : useFull i B U k r.hi <;>
      simp [Correct,allows,Second.pick,l,u,Second.Opposite] at a b small enough ⊢ <;> grind

end KMST.Boost.Sweep
