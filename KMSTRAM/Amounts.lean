import KMSTRAM.OrderRun

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.RAM
open Growth PrizeFlow Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {s u₁ : ι → Cash} {d : ι → Rat} {us vs : ι → List Nat} {v : ι → Nat}
  {E : ι → PrizeFlow.Set} {a : ι → Budget} {b : ι → Band} {bs : ι → List Band}
  {r : ι → Row} {rs : ι → List (Support.Weight Row)} {f : ι → PrizeFlow.Frame}
  {o : ι → Offer} {es : ι → List Edge} {e : ι → Edge}
  {z : ι → Alarm} {pop : ι → Population} {st : ι → PrizeFlow.State Population}

variable {as : ι → List History.Stage} {vs₁ : ι → List History.View} {vw : ι → History.View}
  {ws : ι → List History.Window} {w : ι → History.Window} {bal : ι → Nat → Rat}
  {op : ι → History.Operation} {stg : ι → History.Stage}
variable {ys : ι → List Reassignment.Row} {ar : ι → Reassignment.Row} {m : ι → Nat}

def demand (n : Nat) (r : Reassignment.Row) :=
  Data.pair (.atom r.id) (.pair (fraction r.cap) (.pair (fraction r.duration) (heights n r.use)))

structure Amount where
  left : Rat
  used : Nat → Rat

namespace Amount

def initial : Amount := ⟨1,fun _ => 0⟩
def pay (a : Amount) (r : Reassignment.Row) := Reassignment.give a.left (a.used r.id) r
def advance (a : Amount) (r : Reassignment.Row) : Amount :=
  ⟨a.left-a.pay r,fun v => a.used v + a.pay r*r.use v⟩
def data (n : Nat) (a : Amount) := Data.pair (fraction a.left) (heights n a.used)
def current (xs : List Reassignment.Row) (k : Nat) := (xs.take k).foldl advance initial
def answer (xs : List Reassignment.Row) (k : Nat) :=
  let a := current xs k
  Reassignment.weights (Reassignment.allocate (xs.drop k) a.left a.used)
def state (n : Nat) (x : Data) (xs : List Reassignment.Row) (k : Nat) :=
  x.pair (.pair (.atom k) (data n (current xs k)))

theorem next {xs : List Reassignment.Row} {k : Nat} (lt : k < xs.length) :
    current xs (k+1) = (current xs k).advance xs[k] := by
  rw [current,List.take_succ_eq_append_getElem lt,List.foldl_append];rfl

theorem answerStep {xs : List Reassignment.Row} {k : Nat} (lt : k < xs.length) :
    answer xs k = ⟨xs[k].id,(current xs k).pay xs[k]⟩ :: answer xs (k+1) := by
  unfold answer
  rw [List.drop_eq_getElem_cons lt,next lt]
  rfl

theorem answerLength (xs : List Reassignment.Row) (k : Nat) : (answer xs k).length = xs.length-k := by
  have size (ys : List Reassignment.Row) (l : Rat) (z : Nat → Rat) :
      (Reassignment.allocate ys l z).length = ys.length := by
    induction ys generalizing l z with
    | nil => rfl
    | cons _ _ ih => rw [Reassignment.allocate];simp [ih]
  simp [answer,Reassignment.weights,size]

def Sized (n m : Nat) (a : Amount) :=
  ∃ d, 0 < d ∧ d ≤ 2^m ∧ Bit.On d m a.left ∧ ∀ v < n, Bit.On d m (a.used v)
def Valid (n b m : Nat) (r : Reassignment.Row) :=
  r.id < n ∧ Bit.On b m r.cap ∧ Bit.On b m r.duration ∧ ∀ v < n, Bit.On b m (r.use v)

theorem Sized.advance {a : Amount} {n m l b : Nat} {r : Reassignment.Row} (h : Sized n l a)
    (fit : Valid n b m r) (pos : 0 < b) (le : b ≤ 2^m) :
    Sized n (l+Bit.allocStep m) (a.advance r) := by
  let clip (f : Nat → Rat) (v : Nat) := if v < n then f v else 0
  let rr := { r with use := clip r.use }
  have ok : Bit.RowFit b m rr := by
    refine ⟨fit.2.1,fit.2.2.1,?_⟩
    intro v
    by_cases lt : v < n
    · simpa [rr,clip,lt] using fit.2.2.2 v lt
    · simpa [rr,clip,lt] using Bit.On.zero b m
  obtain ⟨d,p,c,left,used⟩ := h
  have valid (v) : Bit.On d l (clip a.used v) := by
    unfold clip
    split
    · exact used _ ‹_›
    · exact .zero _ _
  obtain ⟨e,ep,el,_,after,spent⟩ := Bit.allocation_step ok pos le p c left valid
  refine ⟨_,ep,el,?_,?_⟩
  · simpa only [rr,clip,if_pos fit.1,Amount.advance,pay,Reassignment.give] using after
  · intro v hv
    simpa only [rr,clip,if_pos fit.1,if_pos hv,Amount.advance,pay,Reassignment.give] using spent v

theorem sized {n b m : Nat} {xs : List Reassignment.Row} (ok : ∀ r ∈ xs, Valid n b m r)
    (pos : 0 < b) (le : b ≤ 2^m) (k : Nat) (len : k ≤ xs.length) :
    Sized n (Bit.allocStep m*k) (current xs k) := by
  induction k with
  | zero =>
    refine ⟨1,Nat.zero_lt_one,Nat.pow_pos (by decide),?_,fun _ _ => .zero _ _⟩
    exact Param.Word.self 1
  | succ k ih =>
    rw [next len,Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le len)).advance (ok _ (List.getElem_mem len)) pos le

end Amount
end KMST.RAM
