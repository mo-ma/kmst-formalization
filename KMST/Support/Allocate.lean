import KMST.Support.Ledger

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Interpret the numerical shares from §6.3 as a law on the actual
suffix choices. The prefix of a later choice cannot use a candidate
processed earlier. This triangular property turns the stored charges
into exact conditional expectations. -/
namespace KMST.Reassignment
open Growth Support

def weights (ys : List Share) : List (Weight Nat) := ys.map (fun s => ⟨s.id,s.prob⟩)
def choices (xs : List Row) := weights (distribution xs)

def Matches (use : Nat → Nat → Rat) : List Row → Prop
  | [] => True
  | x::xs => use x.id x.id = x.duration ∧
      (∀ y ∈ xs, use x.id y.id = x.use y.id ∧ use y.id x.id = 0) ∧ Matches use xs

def restricted (inside : Nat → Bool) (r : Row → Rat) (xs : List Row) :=
  total (fun x => if inside x.id then r x else 0) xs

def unpaid (inside : Nat → Bool) (xs : List Row) (z : Nat → Rat) :=
  restricted inside (fun x => x.cap - z x.id) xs

def used (inside : Nat → Bool) (xs : List Row) (use : Nat → Nat → Rat) (v : Nat) :=
  restricted inside (fun x => use v x.id) xs

variable {xs : List Row} {use : Nat → Nat → Rat} {T beta D : Rat}

theorem allocated_id (xs : List Row) (q : Rat) (z : Nat → Rat) :
    (weights (allocate xs q z)).map Weight.item = xs.map Row.id := by
  induction xs generalizing q z with
  | nil => rfl
  | cons x xs ih =>
    rw [allocate,weights,List.map_cons,List.map_cons,List.map_cons]
    exact congrArg (x.id :: ·) (ih _ _)

theorem advance_unpaid (x : Row) (xs : List Row) (inside : Nat → Bool) (z : Nat → Rat)
    (p : Rat) (agree : ∀ y ∈ xs, use x.id y.id = x.use y.id) :
    unpaid inside xs (fun i => z i + p * x.use i) =
      unpaid inside xs z - p * used inside xs use x.id := by
  induction xs with
  | nil => simp only [unpaid,used,restricted,total];grind
  | cons y xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp agree
    have eq := ih b
    simp only [unpaid,used,restricted,total] at eq ⊢
    split <;> grind

theorem charges (matchRows : Matches use xs) (inside : Nat → Bool) (q : Rat) (z : Nat → Rat) :
    let ys := allocate xs q z
    unpaid inside xs z - avg (weights ys) (used inside xs use) = total (lossOn inside) ys := by
  induction xs generalizing q z with
  | nil => simp only [allocate,unpaid,restricted,weights,List.map_nil,total,avg];grind
  | cons x xs ih =>
    obtain ⟨duration,agree,rest⟩ := matchRows
    let p := give q (z x.id) x
    let z' := fun i => z i + p * x.use i
    let ys := allocate xs (q-p) z'
    have recEq : unpaid inside xs z' - avg (weights ys) (used inside xs use) =
        total (lossOn inside) ys := ih rest (q-p) z'
    have advance : unpaid inside xs z' = unpaid inside xs z - p * used inside xs use x.id :=
      advance_unpaid x xs inside z p (fun y h => (agree y h).1)
    have tail : avg (weights ys) (used inside (x::xs) use) =
        avg (weights ys) (used inside xs use) := by
      apply avg_congr
      intro v hv
      unfold ys at hv
      rw [allocated_id] at hv
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      simp [used,restricted,total,(agree _ hy).2,Rat.zero_add]
    let a : Share := ⟨x.id,p,x.cap,z x.id + p * x.duration⟩
    change ((if inside x.id then x.cap - z x.id else 0) + unpaid inside xs z) -
      (p * used inside (x::xs) use x.id + avg (weights ys) (used inside (x::xs) use)) =
      lossOn inside a + total (lossOn inside) ys
    have first : used inside (x::xs) use x.id =
        (if inside x.id then x.duration else 0) + used inside xs use x.id := by
      simp only [used,restricted,total,duration]
    rw [first,tail]
    simp only [lossOn,a]
    split <;> grind

theorem choices_spec (valid : Valid T xs) (ht : 0 < T) (hb : beta ≤ 1) (hd : 0 ≤ D)
    (capacity : total Row.cap xs = T + (1-beta)*D) (matchRows : Matches use xs) :
    Law (choices xs) ∧ (choices xs).map Weight.item = xs.map Row.id ∧
    ∀ inside, restricted inside Row.cap xs - avg (choices xs) (used inside xs use)
      ≤ (1-beta)*D := by
  obtain ⟨_,safe,norm,_⟩ := net_loss valid ht hb hd capacity
  refine ⟨⟨?_,?_⟩,allocated_id _ _ _,?_⟩
  · intro d hd
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hd
    exact (safe _ hs).1
  · rw [choices,weights,total_map];exact norm
  intro inside
  have eq := charges matchRows inside 1 (fun _ => 0)
  have same : unpaid inside xs (fun _ => 0) = restricted inside Row.cap xs := by
    apply total_congr
    intro d _
    split <;> grind
  rw [same] at eq
  rw [choices,distribution,eq]
  exact loss_on_comparator valid ht hb hd capacity inside

end KMST.Reassignment
