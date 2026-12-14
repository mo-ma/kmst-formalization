import KMSTRAM.Peel
import KMST.Bit.Bisect

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {ask : ι → Query} {r : ι → Search.Result}

def ends (b : Search.Result) := (b.lo,b.hi)
def halves (q : Query) (z : Rat × Rat) : Rat × Rat :=
  let m := (z.1+z.2)/2
  if (q m).1 then (z.1,m) else (m,z.2)

theorem ends_succ (q : Query) (j : Nat) (a b : Rat) :
    ends (bisect q (j+1) a b) = halves q (ends (bisect q j a b)) := by
  induction j generalizing a b with
  | zero =>
    rw [bisect,bisect]
    unfold halves
    dsimp only [ends,bisect]
    cases (q ((a+b)/2)).1 <;> rfl
  | succ j ih =>
    rw [bisect]
    conv => rhs;rw [bisect]
    cases test : (q ((a+b)/2)).1 with
    | true => exact ih _ _
    | false => exact ih _ _

def bracket (b : Search.Result) := Data.pair (fraction b.lo) (fraction b.hi)
def trial (ask : ι → Query) (m : Steps n) := bisect (ask m.1) m.2.val 0 1
def trialEnv (x : ι → Data) (ask : ι → Query) (m : Steps n) :=
  Data.pair (x m.1) (bracket (trial ask m))
def middle (ask : ι → Query) (m : Steps n) := ((trial ask m).lo + (trial ask m).hi)/2

theorem trial_prices (ask : ι → Query) (count : Bound src n) :
    Precision (fun m : Steps n => src m.1) (fun m => (trial ask m).lo) ∧
    Precision (fun m : Steps n => src m.1) (fun m => (trial ask m).hi) := by
  have size : Bound (fun m : Steps n => src m.1) (fun m => m.2.val) :=
    (count.pull (fun m : Steps n => m.1)).mono (fun m => Nat.le_of_lt m.2.isLt)
  exact ⟨Precision.of_small size (fun m => (Bit.bisect_spec _ _).low.small),
    Precision.of_small size (fun m => (Bit.bisect_spec _ _).high.small)⟩

theorem Counter.bisect (count : Counter src x n) (s : Space src x) (q : ι → Query)
    (query : Space (fun m : Steps n => src m.1) (trialEnv x q) →
      Fraction (fun m : Steps n => src m.1) (trialEnv x q) (middle q) →
      Decides (fun m : Steps n => src m.1) (trialEnv x q) (fun m => (q m.1 (middle q m)).1)) :
    Fast src x (fun j => bracket (Search.bisect (q j) (n j) 0 1)) := by
  let ix (m : Steps n) := m.1
  refine count.run.iterate count.bound bracket (fun j a => Search.bisect (q j) a 0 1)
    (Fast.fixed _ _ (.pair (fraction 0) (fraction 1))) ?_
  have arg := Fast.id (fun m : Steps n => src m.1) (trialEnv x q)
  obtain ⟨lo,hi⟩ := trial_prices q count.bound
  have a : Fraction _ _ (fun m : Steps n => (trial q m).lo) := ⟨arg.snd.fst,lo⟩
  have b : Fraction _ _ (fun m : Steps n => (trial q m).hi) := ⟨arg.snd.snd,hi⟩
  have mid := (a.add b).div (.const _ _ 2)
  have space := (s.pull ix).extend ((Foot.price lo).pair (Foot.price hi))
  have test := query space mid
  refine (test.branch (a.run.pair mid.run) (mid.run.pair b.run)).congr ?_
  intro m
  let encode (e : Rat × Rat) := Data.pair (fraction e.1) (fraction e.2)
  have step := congrArg encode (ends_succ (q m.1) m.2.val 0 1)
  apply Eq.trans _ step.symm
  change (if (q m.1 (middle q m)).1 then _ else _) = encode (halves (q m.1) (ends (trial q m)))
  simp only [halves,ends,middle]
  split <;> rfl

end KMST.RAM
