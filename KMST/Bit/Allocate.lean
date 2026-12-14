import KMST.Bit.Compress
import KMST.History.Batch

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A reassignment row shares one input scale across its data. Updating
the remaining probability and all used capacities requires one new
inverse and a fixed number of copies of this scale. -/
namespace KMST.Bit
open Reassignment Support

structure RowFit (b m : Nat) (r : Row) : Prop where
  cap : On b m r.cap
  time : On b m r.duration
  use : ∀ v, On b m (r.use v)

def allocStep (m : Nat) := m+1+m+m+1

variable {b d n m k : Nat} {q : Rat} {z : Nat → Rat} {x : Row} {xs : List Row}

theorem given (r : RowFit b m x) (bp : 0 < b) (bl : b ≤ 2^m)
    (dl : d ≤ 2^n) (left : On d n q) (used : ∀ v, On d n (z v)) :
    let f := x.duration⁻¹
    On (d*b*f.den) (n+m+1+m) (give q (z x.id) x) := by
  have inv := (r.time.small bp bl).inv
  have cap : On (d*b) (n+m) x.cap := by
    rw [Nat.mul_comm d,Nat.add_comm];exact r.cap.widen dl
  dsimp only [give]
  split
  · exact ((left.widen bl).widen inv.2).mono (by omega)
  · rw [Rat.div_def];exact (cap.minus ((used _).widen bl)).mul (On.self inv)

theorem allocation_step (r : RowFit b m x) (bp : 0 < b) (bl : b ≤ 2^m)
    (dp : 0 < d) (dl : d ≤ 2^n) (left : On d n q) (used : ∀ v, On d n (z v)) :
    let p := give q (z x.id) x
    ∃ e, 0 < e ∧ e ≤ 2^(n+allocStep m) ∧ On e (n+allocStep m) p ∧
      On e (n+allocStep m) (q-p) ∧ ∀ v, On e (n+allocStep m) (z v + p*x.use v) := by
  intro p
  have inv := (r.time.small bp bl).inv
  have amt := given r bp bl dl left used
  let f := (x.duration⁻¹).den
  let e := d*b*f*b
  have past (a : Rat) (old : On d n a) : On e (n+m+1+m+m) a :=
    (((old.widen bl).widen inv.2).widen bl).mono (by omega)
  have pay := amt.widen bl
  rw [show n+allocStep m = n+m+1+m+m+1 by unfold allocStep;omega]
  refine ⟨e,Nat.mul_pos (Nat.mul_pos (Nat.mul_pos dp bp) (x.duration⁻¹).den_pos) bp,
    ?_,pay.mono (Nat.le_succ _),(past _ left).minus pay,?_⟩
  · apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul dl bl) inv.2) bl)
    rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro v
  exact (past _ (used v)).plus (amt.mul (r.use v))

theorem allocation_bits (rows : ∀ x ∈ xs, RowFit b m x) (bp : 0 < b) (bl : b ≤ 2^m)
    (dp : 0 < d) (dl : d ≤ 2^n) (left : On d n q) (used : ∀ v, On d n (z v)) :
    ∀ w ∈ allocate xs q z, Small (n+allocStep m * xs.length) w.prob := by
  induction xs generalizing n d q z with
  | nil => simp [allocate]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp rows
    obtain ⟨e,ep,el,prob,rem,spent⟩ := allocation_step head bp bl dp dl left used
    rw [List.length_cons,Nat.mul_succ,show n+(allocStep m*xs.length+allocStep m) =
      n+allocStep m+allocStep m*xs.length by omega,allocate]
    intro w hw
    rcases List.mem_cons.mp hw with rfl|mem
    · exact (prob.small ep el).mono (Nat.le_add_right _ _)
    exact ih tail ep el rem spent w mem

theorem choices_bits (rows : ∀ x ∈ xs, RowFit b m x) (bp : 0 < b) (bl : b ≤ 2^m) :
    ∀ w ∈ choices xs, Small (allocStep m * xs.length) w.mass := by
  have one : On 1 0 1 := Param.Word.self _
  have h := allocation_bits rows bp bl Nat.zero_lt_one (Nat.le_refl (2^0)) one
    (z := fun _ => 0) (fun _ => .zero _ _)
  rw [Nat.zero_add] at h
  intro w hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
  exact h _ hx

end KMST.Bit
