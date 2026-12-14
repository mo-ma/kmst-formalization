import KMSTRAM.TreeSpace
import KMST.Bit.Metric

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {G H : ι → Graph} {M : Nat} {us vs : ι → List Nat} {v r : ι → Nat}
  {a : ι → Tree} {es : ι → List Edge} {q : ι → KMST.Test.Scale}
  {E : ι → PrizeFlow.Set} {c : ι → PrizeFlow.Connection} {l : ι → PrizeFlow.Labels}

def gridCell (a : Test.Slot) := Data.pair (fraction a.low) (.pair (fraction a.high) (.atom a.cap))

structure SweepJob where
  G : Graph
  root : Nat
  now : PrizeFlow.Labels
  prior : PrizeFlow.Labels
  slots : List Test.Slot
  conn : Connected G
  hr : root < G.n
  zero : now root = 0
  prev : prior root = 0
  clear : Test.Clear root prior slots G
  valid : ∀ a ∈ slots, a.Valid
  ordered : slots.Pairwise (fun a b => a.high ≤ b.low)

namespace SweepJob

def current (s : SweepJob) (n : Nat) := Bit.afterSlots s.root s.now (s.slots.take n) s.G
def old (s : SweepJob) (n : Nat) := Bit.afterSlots s.root s.prior (s.slots.take n) s.G
def result (s : SweepJob) (n : Nat) :=
  Test.sweep s.root s.now s.prior (s.slots.drop n) (s.current n) (s.old n)
def state (s : SweepJob) (x : Data) (n : Nat) :=
  x.pair (.pair (.atom n) (.pair (graph (s.current n)) (graph (s.old n))))

theorem next (s : SweepJob) {k : Nat} (hk : k < s.slots.length) (l : PrizeFlow.Labels) :
    Bit.afterSlots s.root l (s.slots.take (k+1)) s.G =
      Test.change (s.slots[k].scale s.root l) (Bit.afterSlots s.root l (s.slots.take k) s.G) := by
  rw [List.take_succ_eq_append_getElem hk]
  generalize s.slots.take k = xs
  suffices ∀ G, Bit.afterSlots s.root l (xs ++ [s.slots[k]]) G =
      Test.change (s.slots[k].scale s.root l) (Bit.afterSlots s.root l xs G) from this s.G
  induction xs with
  | nil => exact fun _ => rfl
  | cons a as ih => exact fun _ => ih _

theorem same (s : SweepJob) (n : Nat) : (s.current n).n = s.G.n ∧ (s.old n).n = s.G.n :=
  ⟨(Bit.after_size _ _ _ _).1,(Bit.after_size _ _ _ _).1⟩

theorem connected (s : SweepJob) (l : PrizeFlow.Labels) (xs : List Test.Slot) :
    Connected (Bit.afterSlots s.root l xs s.G) := by
  suffices ∀ G, Connected G → Connected (Bit.afterSlots s.root l xs G) from this _ s.conn
  induction xs with
  | nil => exact fun _ h => h
  | cons _ _ ih => exact fun _ h => ih _ (Test.change_conn _ h)

theorem stillClear (s : SweepJob) (n : Nat) :
    Test.Clear s.root s.prior (s.slots.drop n) (s.old n) := by
  unfold old
  have h := s.clear
  rw [← List.take_append_drop n s.slots] at h
  generalize s.slots.take n = xs at *
  suffices ∀ G, Test.Clear s.root s.prior (xs ++ s.slots.drop n) G →
      Test.Clear s.root s.prior (s.slots.drop n) (Bit.afterSlots s.root s.prior xs G) from this _ h
  clear h
  induction xs with
  | nil => exact fun _ h => h
  | cons _ _ ih => exact fun _ h => ih _ h.2

theorem sound (s : SweepJob) (n : Nat) {c : PrizeFlow.Connection} (hit : s.result n = some c) :
    Test.Success s.root s.now s.prior (s.slots.drop n) (s.current n) (s.old n) c :=
  Test.sweep_success (fun _ ha => s.valid _ (List.drop_subset _ _ ha)) s.ordered.drop
    (s.connected _ _) (s.connected _ _) ((s.same n).2.trans (s.same n).1.symm)
    (by rw [(s.same n).1];exact s.hr) s.zero s.prev (s.stillClear n) hit

theorem recurrence (s : SweepJob) {k : Nat} (hk : k < s.slots.length) :
    s.result k =
      match Test.directTest (s.slots[k].scale s.root s.now) (s.current k) with
      | some c => some (Test.startConnection (s.old k) c)
      | none => (s.result (k+1)).map
          (Test.descend (s.slots[k].scale s.root s.now) (s.current k) (s.old k)) := by
  unfold result current old
  rw [List.drop_eq_getElem_cons hk,Test.sweep,s.next hk,s.next hk]
  cases Test.directTest _ _ <;> rfl

end SweepJob

end KMST.RAM
