import KMST.PrizeFlow.Merge

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Simultaneous budget identities. The inequality is maintained for
every comparison tree. Exact accounting holds for a union of current
components, in particular every inactive component eligible for later
pruning. -/
namespace KMST.PrizeFlow
open Growth

structure Entry where
  area : Nat → Bool
  drop : Rat

structure Budget where
  cash : Cash
  trace : Trace
  locked : Rat
  receipts : List Entry

namespace Budget
def beginWith (p : Nat → Rat) : Budget := ⟨start p,[],0,[]⟩
def advance (a : Budget) (i : Input) (d : Rat) : Budget :=
  {a with cash := spend a.cash d,trace := extend a.trace (group i a.cash) d}
def add (a : Budget) (i : Input) (E : Set) (beta D : Rat) : Budget :=
  {a with
    cash := merge i a.cash E (beta*D)
    locked := a.locked + frozen i a.cash E (beta*D)
    receipts := ⟨hit a.cash E,D⟩ :: a.receipts}

def drops (a : Budget) (us : List Nat) :=
  total (fun e => if us.any e.area then e.drop else 0) a.receipts

structure Sound (i : Input) (p : Nat → Rat) (beta : Rat) (a : Budget) : Prop where
  regular : Regular i a.cash
  positive : Nonneg a.trace
  lower : ∀ us : List Nat, us.Nodup → us ⊆ i.vertices →
    total p us + beta * a.drops us ≤
      mass a.trace (meets i us) + available i a.cash us + a.locked
  exactSum : ∀ us : List Nat, us.Nodup → us ⊆ i.vertices → Closed a.cash us →
    total p us + beta * a.drops us =
      mass a.trace (meets i us) + available i a.cash us + if i.root ∈ us then a.locked else 0

variable {i : Input} {p : Nat → Rat} {beta D d : Rat} {a : Budget} {E : Set}

theorem initial (zero : p i.root = 0) (nn : ∀ v ∈ i.vertices, 0 ≤ p v) (beta : Rat) :
    Sound i p beta (beginWith p) := by
  refine ⟨regular_start zero nn,by intro _ h;contradiction,?_,?_⟩
  · intro us nd sub
    simp only [beginWith,drops,mass,total,available_start nd sub]
    grind
  · intro us nd sub _
    simp only [beginWith,drops,mass,total,available_start nd sub]
    grind

theorem Sound.advance (ok : Sound i p beta a) (time : Affordable i a.cash d) :
    Sound i p beta (a.advance i d) := by
  refine ⟨ok.regular.spend time,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with mem|prev
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
      exact time.1
    · exact ok.positive x prev
  · intro us nd sub
    have h := ok.lower us nd sub
    have eq := ok.regular.spending us d
    rw [Budget.advance]
    simp only [mass_extend,drops] at h ⊢
    grind
  · intro us nd sub closed
    have h := ok.exactSum us nd sub closed
    have eq := ok.regular.spending us d
    rw [Budget.advance]
    simp only [mass_extend,drops] at h ⊢
    grind

theorem drops_add (a : Budget) (i : Input) (E : Set) (beta D : Rat) (us : List Nat) :
    (a.add i E beta D).drops us = (if overlap a.cash E us then D else 0) + a.drops us := rfl

theorem Sound.add (ok : Sound i p beta a) (valid : E.valid i) (nn : 0 ≤ beta*D) :
    Sound i p beta (a.add i E beta D) := by
  have poolNN : 0 ≤ value i a.cash (hit a.cash E) := by
    apply total_nonneg;intro u hu;split
    · exact ok.regular.nn _ hu
    · exact Rat.le_refl
  have frozenNN : 0 ≤ frozen i a.cash E (beta*D) := by unfold frozen pool;grind
  refine ⟨ok.regular.merge valid nn,ok.positive,?_,?_⟩
  · intro us nd sub
    have old := ok.lower us nd sub
    have gain := ok.regular.bonus valid us (beta*D)
    rw [drops_add]
    simp only [Budget.add,Rat.mul_add]
    cases he : overlap a.cash E us <;> simp [he,Rat.mul_zero] at gain ⊢ <;> grind
  · intro us nd sub closed
    have old := ok.exactSum us nd sub (closed.previous ok.regular)
    have gain := ok.regular.exact_merge valid closed
    rw [drops_add]
    simp only [Budget.add]
    grind

end Budget
end KMST.PrizeFlow
