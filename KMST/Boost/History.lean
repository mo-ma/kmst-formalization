import KMST.Boost.Main

namespace KMST.Boost.Sync
open Growth Flow Augment
set_option autoImplicit false

local instance : Tuning := numerical
variable {i j : Input} {t u t' u' T U : Trace} {v a b d : Rat} {ss zs : List Site}
  {A X : List Nat} {S P : Nat → Bool} {w : Nat} {c q : Site} {n m : Nat}

def spent (A : List Nat) (S : Nat → Bool) : Test :=
  fun s => S s.owner && !(A.any s.side)

def Away (A : List Nat) (S : Nat → Bool) := ∀ x ∈ A, S x = false

def region (i : Input) (S : Nat → Bool) := i.vertices.filter S

/-- A closed set disjoint from A has never been charged by a component
that intersects A. Its charges equal all payments by its vertices. -/
structure History (i : Input) (t : Trace) : Prop where
  cap : ∀ w ∈ i.vertices, w ∉ i.fixed → mass t (owner i w) ≤ i.price
  sum : ∀ S, Closed i t S → ∀ A : List Nat, i.root ∈ A → Away A S →
    mass t (spent A S) = mass t (assigned i (region i S))

theorem empty (i : Input) : History i [] :=
  ⟨fun _ _ _ => i.priceNonneg,fun _ _ _ _ _ => rfl⟩

theorem History.change (h : History i t) (eq : Equal t u) : History i u := by
  constructor
  · intro w hw away
    rw [← eq]
    exact h.cap w hw away
  · intro S cl A root away
    rw [← eq,← eq]
    exact h.sum _ ((eq.closed i _).mpr cl) A root away

theorem charge_eq (l : Burst i t ss d) (cl : Closed i t S)
    (root : i.root ∈ A) (away : Away A S) (hc : c ∈ ss) :
    spent A S c = assigned i (region i S) c := by
  have eq : c.owner ∈ region i S ↔ S c.owner = true := by
    simp [region,l.index _ hc]
  have mem (h : S c.owner = true) (w : Nat) (hw : w ∈ A) : c.side w = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have := l.joined c hc S cl w hit
    rw [h,away _ hw] at this;contradiction
  cases h : S c.owner with
  | false => simp [spent,assigned,h,eq]
  | true =>
    have no : A.any c.side = false := List.any_eq_false.mpr
      (fun w hw yes => by rw [mem h w hw] at yes;contradiction)
    simp [spent,assigned,h,eq,no,nonroot,mem h _ root]

theorem History.advance (h : History i t) (l : Burst i t ss d) (nn : 0 ≤ b) (le : b ≤ d) :
    History i (extend t ss b) := by
  constructor
  · intro w hw no
    by_cases found : ∃ c ∈ ss, c.owner = w
    · obtain ⟨c,hc,rfl⟩ := found
      have cap := (l.pays c hc no).2
      have := Rat.mul_le_mul_of_nonneg_right le (rate_nonneg ss (owner i c.owner))
      rw [mass_extend] at cap ⊢
      grind
    · have eq : Growth.rate ss (owner i w) = 0 := by
        apply rate_zero
        intro c hc
        have : c.owner ≠ w := fun e => found ⟨c,hc,e⟩
        simp [owner,this]
      rw [mass_extend,eq,Rat.mul_zero,Rat.add_zero]
      exact h.cap w hw no
  · intro S cl A root away
    have before := closed_before _ _ nn cl
    have eq : Growth.rate ss (spent A S) = Growth.rate ss (assigned i (region i S)) := by
      apply total_congr
      intro c hc
      rw [charge_eq l before root away hc]
    rw [mass_extend,mass_extend,h.sum _ before A root away,eq]

theorem History.amount (h : History i t) (cl : Closed i t S) (root : i.root ∈ A)
    (away : Away A S) :
    mass t (spent A S) = total (fun w => mass t (owner i w)) (region i S) :=
  (h.sum _ cl A root away).trans (PrizeFlow.assigned_eq i t
    (List.Nodup.sublist List.filter_sublist List.nodup_range)).symm

end KMST.Boost.Sync
