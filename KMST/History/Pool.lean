import KMST.History.Batch

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Ordinary mergers pool only positive incoming balances. A nonroot
merger selects one survivor proportionally. If all balances vanish no
one survives. A root merger freezes all incoming funds. -/
namespace KMST.History
open Growth Support

structure Pool where
  incoming : List Nat
  funds : Nat → Rat
  root : Bool

namespace Pool

def amount (p : Pool) := total p.funds p.incoming
def frozen (p : Pool) := if p.root then p.amount else 0
def pay (p : Pool) (o : Option Nat) (u : Nat) := if o = some u then p.amount else 0
def draw (p : Pool) : List (Weight (Option Nat)) :=
  if p.root || p.incoming.isEmpty then pureRow none
  else p.incoming.map (fun u => ⟨some u,p.funds u / p.amount⟩)

structure Legal (p : Pool) : Prop where
  nd : p.incoming.Nodup
  positive : ∀ u ∈ p.incoming, 0 < p.funds u
  outside : ∀ u, u ∉ p.incoming → p.funds u = 0

variable {p : Pool}

theorem Legal.nn (ok : Legal p) : 0 ≤ p.amount :=
  total_nonneg (fun u h => Rat.le_of_lt (ok.positive u h))

theorem Legal.pos (ok : Legal p) (ne : p.incoming ≠ []) : 0 < p.amount := by
  have all := ok.positive
  rw [amount]
  cases h : p.incoming with
  | nil => contradiction
  | cons u us =>
    rw [h] at all
    obtain ⟨pos,tail⟩ := List.forall_mem_cons.mp all
    have := total_nonneg (f := p.funds) (xs := us) (fun x hx => Rat.le_of_lt (tail x hx))
    rw [total];grind

theorem Legal.law (ok : Legal p) : Law p.draw := by
  rw [draw];split
  · exact pure_law _
  · rename_i active
    have ne : p.incoming ≠ [] := by intro h;simp [h] at active
    have pos := ok.pos ne
    refine ⟨?_,?_⟩
    · intro d hd
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      change 0 ≤ p.funds u / p.amount
      exact Rat.le_of_mul_le_mul_right (by
        rw [Rat.zero_mul,Rat.div_mul_cancel (by grind)]
        exact Rat.le_of_lt (ok.positive u hu)) pos
    · rw [total_map]
      change total (fun u => p.funds u / p.amount) p.incoming = 1
      have eq (u : Nat) : p.funds u / p.amount = (1 / p.amount) * p.funds u := by
        rw [Rat.div_def,Rat.div_def];grind
      simp only [eq,total_mul]
      exact Rat.div_mul_cancel (by change p.amount ≠ 0;grind)

theorem drawn (p : Pool) :
    ∀ d ∈ p.draw, match d.item with
      | none => p.root = true ∨ p.incoming = []
      | some u => p.root = false ∧ u ∈ p.incoming := by
  intro d hd
  rw [draw] at hd
  split at hd
  · rename_i test
    simp only [pureRow,List.mem_singleton] at hd
    subst d;simpa using test
  · rename_i test
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    exact ⟨(Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr test)).1,hu⟩

theorem Legal.mean (ok : Legal p) (u : Nat) :
    avg p.draw (fun o => p.pay o u) = if p.root then 0 else p.funds u := by
  rw [draw];split
  · rename_i test
    rw [pure_avg]
    cases root : p.root with
    | true => simp [pay]
    | false =>
      have emp : p.incoming = [] := by simpa [root] using test
      simp [pay,ok.outside u (by simp [emp])]
  · rename_i active
    have ne : p.incoming ≠ [] := by intro h;simp [h] at active
    have pos := ok.pos ne
    have no : p.root = false := by cases h : p.root <;> simp_all
    rw [avg,total_map,if_neg (by simp [no])]
    calc
      _ = total (fun v => if v = u then p.funds u else 0) p.incoming := by
        apply total_congr
        intro v _
        by_cases eq : v = u
        · subst v
          simp only [pay,↓reduceIte];exact Rat.div_mul_cancel (by grind)
        · simp [pay,eq,Rat.mul_zero]
      _ = _ := by
        rw [once _ ok.nd];split
        · rfl
        · exact (ok.outside u (by assumption)).symm

theorem Legal.account (ok : Legal p) (base : Nat → Rat) {us : List Nat} (nd : us.Nodup) :
    total (fun v => base v + p.funds v) us -
      avg p.draw (onSet (fun o v => base v + p.pay o v) us) ≤ p.frozen := by
  have sum : avg p.draw (onSet (fun o v => base v + p.pay o v) us) =
      total base us + total (fun v => if p.root then 0 else p.funds v) us := by
    clear nd
    induction us with
    | nil =>
      rw [total,total,Rat.zero_add]
      exact avg_empty p.draw
    | cons v us ih =>
      change avg p.draw (fun o => (base v + p.pay o v) +
        onSet (fun o u => base u + p.pay o u) us o) = _
      rw [avg_add,avg_add,avg_fixed ok.law,ok.mean,ih,total,total]
      grind
  rw [total_add,sum,frozen]
  cases reach : p.root with
  | false => simp only [Bool.false_eq_true,↓reduceIte];grind
  | true =>
    have le : total p.funds us ≤ p.amount := by
      rw [restrict_sum ok.nd nd ok.outside]
      have nn : 0 ≤ total (fun u => p.funds u -
          (if inside us u then p.funds u else 0)) p.incoming := by
        apply total_nonneg
        intro u hu;have := ok.positive _ hu;split <;> grind
      rw [total_sub] at nn
      unfold amount;grind
    simp only [↓reduceIte]
    rw [total_zero (f := fun _ => 0) (fun _ _ => rfl)]
    grind

end Pool
end KMST.History
