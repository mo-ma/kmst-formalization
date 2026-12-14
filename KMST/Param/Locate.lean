import KMST.Param.Input

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Extract two actual limiting traces from the endpoints of the first
price bisection. At the common parameter, the left value is below or
equal to the threshold. The right tree reaches the quota or the right
value is above or equal to the threshold. Equality of the two limiting
values is a separate continuity assertion. -/
namespace KMST.Param
open Growth Search

def Limiting (i : Input) (p : Form) (x z : Rat) :=
  0 ≤ p.eval x ∧ 0 ≤ p.eval z ∧ weak (rows x (record i p x).tests) z

def limitTrace (i : Input) (p : Form) (x z : Rat) :=
  realize (record i p x).out.trace z

def limitValue (i : Input) (p : Form) (k : Nat) (x z : Rat) :=
  (value i p k (record i p x).out).eval z

variable {i : Input} {p u : Form} {x y z t : Rat} {k : Nat}

theorem prices_between (hx : 0 ≤ p.eval x) (hz : 0 ≤ p.eval z)
    (ht : 0 < t) (le : t ≤ 1) : 0 ≤ p.eval (mix x z t) := by
  rw [mix_eval]
  have := Rat.mul_nonneg (Rat.le_of_lt ht) hx
  have := Rat.mul_nonneg (show 0 ≤ 1-t by grind) hz
  grind

theorem Limiting.reproduce (lim : Limiting i p x z) (ht : 0 < t) (le : t ≤ 1) :
    let y := mix x z t
    (record i p x).out.eval y = run (point i p y) ∧
    pruned (point i p x) = pruned (point i p y) ∧
    Durations (record i p x).out x y := by
  obtain ⟨hx,hz,weakly⟩ := lim
  have hy := prices_between hx hz ht le
  have hs := replay_signs weakly ht le
  have eq := replay hx hy hs
  exact ⟨eq.1,pruned_eq hx hy hs,eq.2⟩

theorem value_eq (i : Input) (p : Form) (k : Nat) (x z : Rat) :
    limitValue i p k x z =
      mass (limitTrace i p x z) (nonroot i) - p.eval z * ((i.G.n-k : Nat) : Rat) := by
  rw [limitValue,value,eval_minus,amount_eval,eval_times];rfl

theorem sample_value (i : Input) (k : Nat) (hx : 0 ≤ p.eval x) :
    limitValue i p k x x = First.value (point i p x) k := by
  rw [value_eq,First.value,lower,← at_sample i hx]
  change _ = mass (limitTrace i p x x) (nonroot i) -
    (if 0 ≤ p.eval x then p.eval x else 0) * ((i.G.n-k : Nat) : Rat)
  rw [if_pos hx]

theorem endpoint (hx : 0 ≤ p.eval x) (hz : 0 ≤ p.eval z)
    (ok : weak (rows x (tests i p u k x)) z) :
    Limiting i p x z ∧
    (First.value (point i p x) k ≤ u.eval x → limitValue i p k x z ≤ u.eval z) ∧
    (u.eval x ≤ First.value (point i p x) k → u.eval z ≤ limitValue i p k x z) := by
  have signs := weak_sign ok (f := comparison i p u k (record i p x).out) List.mem_cons_self
  rw [comparison,eval_minus,eval_minus] at signs
  change (0 ≤ limitValue i p k x x - u.eval x → 0 ≤ limitValue i p k x z - u.eval z) ∧
    (limitValue i p k x x - u.eval x ≤ 0 → limitValue i p k x z - u.eval z ≤ 0) at signs
  rw [sample_value i k hx] at signs
  refine ⟨⟨hx,hz,?_⟩,by grind,by grind⟩
  intro f hf
  apply ok
  rw [tests,rows,List.flatMap_cons]
  exact List.mem_append_right _ hf

end KMST.Param

namespace KMST.First
open Search Growth Param

def priceLine (B : Rat) : Form := ⟨0,upper B⟩
def cutoff (B : Rat) := Form.constant (threshold explicit B)
def digitsFor (i : Input) (B : Rat) := precision i (priceLine B) (cutoff B)

def constraintsAt (i : Input) (B : Rat) (k : Nat) (x : Rat) :=
  rows x (tests i (priceLine B) (cutoff B) k x)

def resolve (i : Input) (B : Rat) (k : Nat) (r : Search.Result) :=
  intersect r (constraintsAt i B k r.hi)

variable {i : Input} {B C x : Rat} {k : Nat} {r : Search.Result}

theorem line_eval (B x : Rat) : (priceLine B).eval x = x * upper B := by
  simp [priceLine,Form.eval,Rat.zero_add,Rat.mul_comm]

theorem line_nonneg (g : Guess explicit B C) (hx : 0 ≤ x) :
    0 ≤ (priceLine B).eval x := by
  rw [line_eval]
  have hb := g.nonneg
  have he := parameters_valid.etaLo
  exact Rat.mul_nonneg hx (Rat.mul_nonneg (by grind) hb)

theorem point_eq (i : Input) (B x : Rat) :
    point i (priceLine B) x = atPrice i (x * upper B) := by
  simp only [point,line_eval,atPrice]
  split <;> simp_all [reprice]

structure Located (i : Input) (B : Rat) (k : Nat) (r : Search.Result) (z : Rat) : Prop where
  left : r.lo ≤ z
  right : z ≤ r.hi
  low : Limiting i (priceLine B) r.lo z
  high : Limiting i (priceLine B) r.hi z
  small : size (point i (priceLine B) r.lo) < k
  below : limitValue i (priceLine B) k r.lo z ≤ threshold explicit B
  other : k ≤ size (point i (priceLine B) r.hi) ∨
    threshold explicit B ≤ limitValue i (priceLine B) k r.hi z

theorem resolve_spec (g : Guess explicit B C)
    (search : Search.Invariant (query i B k) (rounds (digitsFor i B) i.G.n) (3*i.G.n) 0 1 r) :
    Located i B k r (resolve i B k r).1 ∧
    (resolve i B k r).2 ≤ 2*(2*i.G.n*perEvent i + 1) := by
  let p := priceLine B
  let u := cutoff B
  have hyp (x : Rat) : weak (constraintsAt i B k x) x := constraints _ _
  have bound (x : Rat) : ∀ f ∈ constraintsAt i B k x,
      f.Sized (Search.bits (digitsFor i B) i.G.n) := tests_sized (input_room i p u) k x
  obtain ⟨lo,hi,wl,wh,work⟩ := intersect_spec search (hyp r.lo) (hyp r.hi)
    (bound r.lo) (bound r.hi)
  let z := (resolve i B k r).1
  have left : r.lo ≤ z := lo
  have right : z ≤ r.hi := hi
  have hz := line_nonneg g (Rat.le_trans search.left left)
  obtain ⟨low,below,_⟩ := endpoint (i := i) (k := k) (u := u)
    (line_nonneg g search.left) hz wl
  obtain ⟨high,_,above⟩ := endpoint (i := i) (k := k) (u := u)
    (line_nonneg g (Rat.le_trans search.left search.ordered)) hz wh
  have l := search.low
  have h := search.high
  simp only [query,← point_eq,decide_eq_false_iff_not,decide_eq_true_eq,not_or] at l h
  have ec (x : Rat) : u.eval x = threshold explicit B := eval_constant _ _
  rw [ec,ec] at below above
  exact ⟨⟨left,right,low,high,Nat.lt_of_not_ge l.1,below (by have := l.2;grind),
    h.imp_right above⟩,Nat.le_trans work (rows_count i p u k r.hi)⟩

theorem locate_first (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (cap : k ≤ i.G.n) (short : Short i (rho explicit B)) (g : Guess explicit B C)
    (pos : 0 < C) (branch : first i B k (digitsFor i B) = .bracket r) :
    Located i B k r (resolve i B k r).1 := by
  have spec := first_spec conn valid cap short g pos (digitsFor i B)
  rw [branch,Correct] at spec
  exact (resolve_spec g spec.1).1

end KMST.First
