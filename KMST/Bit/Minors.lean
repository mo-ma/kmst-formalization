import KMST.Bit.Determinant
import KMST.Support.Kernel

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Every current minor is an original minor divided by the same pivot
minor and the appropriate power of the input denominator. The invariant
allows repeated coordinates and columns. -/
namespace KMST.Bit
open Support

structure Minors {α : Type} (d b n : Nat) (fs : List (α → Rat)) (xs : List α) : Prop where
  pos : 0 < b
  bound : b ≤ 2^n
  fit : ∀ us ⊆ fs, ∀ ys ⊆ xs, us.length = ys.length → ys.length ≤ fs.length →
    On (b*d^ys.length) n (det us ys)

variable {α β : Type} {d b m n : Nat} {f : α → Rat} {p : α}
  {fs : List (α → Rat)} {xs : List α}

theorem initial_minors (size : fs.length ≤ 2^m) (fit : ∀ f ∈ fs, ∀ x ∈ xs, On d n (f x)) :
    Minors d 1 ((n+m)*fs.length) fs xs := by
  refine ⟨Nat.zero_lt_one,Nat.pow_pos (by decide),?_⟩
  intro us su ys sy eq le
  rw [Nat.one_mul]
  exact (det_bound (d := d) (fun _ hf _ hx => fit _ (su hf) _ (sy hx)) eq (Nat.le_trans le size)).mono
    (Nat.mul_le_mul_left _ le)

theorem Minors.entry (mnr : Minors d b n fs xs) (hf : f ∈ fs) (hx : p ∈ xs) :
    On (b*d) n (f p) := by
  have h := mnr.fit [f] (by simpa using hf) [p] (by simpa using hx) rfl
    (List.length_pos_iff.mpr (List.ne_nil_of_mem hf))
  rw [det_single,List.length_singleton,Nat.pow_one] at h
  exact h

theorem Minors.sub {gs : List (α → Rat)} {ys : List α} (a : Minors d b n fs xs)
    (sf : gs ⊆ fs) (sy : ys ⊆ xs) (le : gs.length ≤ fs.length) : Minors d b n gs ys :=
  ⟨a.pos,a.bound,fun _ hu _ hv eq size =>
    a.fit _ (List.Subset.trans hu sf) _ (List.Subset.trans hv sy) eq (Nat.le_trans size le)⟩

theorem unmap {h : α → β} {ys : List β} (sub : ys ⊆ xs.map h) :
    ∃ us ⊆ xs, ys = us.map h := by
  induction ys with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons y ys ih =>
    obtain ⟨mem,rest⟩ := List.cons_subset.mp sub
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    obtain ⟨us,hu,rfl⟩ := ih rest
    exact ⟨x::us,List.cons_subset.mpr ⟨hx,hu⟩,rfl⟩

theorem Minors.pull (a : Minors d b n fs xs) {h : β → α} {ys : List β}
    (sub : ys.map h ⊆ xs) : Minors d b n (fs.map (fun g y => g (h y))) ys := by
  refine ⟨a.pos,a.bound,?_⟩
  intro us su zs sz eq size
  obtain ⟨vs,hv,rfl⟩ := unmap su
  rw [List.length_map] at eq size
  rw [det_map]
  have good : zs.map h ⊆ xs :=
    List.Subset.trans (List.map_subset _ sz) sub
  simpa only [List.length_map] using a.fit vs hv _ good
    (by rw [List.length_map,eq]) (by rw [List.length_map];exact size)

private theorem cancel_pivot {v x : Rat} {q : Int} {k : Nat}
    (eq : v * ((b*d:Nat):Rat) = q) (fit : On (b*d^(k+1)) n (v*x)) :
    On (q.natAbs*d^k) n x := by
  obtain ⟨r,hr,le⟩ := fit
  have swap : v*x*((b*d^(k+1):Nat):Rat) = x*((q:Rat)*((d^k:Nat):Rat)) := by
    rw [← eq,Nat.pow_succ]
    simp only [Rat.natCast_mul]
    grind
  rw [swap] at hr
  by_cases pos : 0 ≤ q
  · refine ⟨r,?_,le⟩
    rw [Rat.natCast_mul,← Rat.intCast_natCast q.natAbs,Int.natAbs_of_nonneg pos]
    exact hr
  · refine ⟨-r,?_,by simpa using le⟩
    have neg : (q.natAbs:Int) = -q := by omega
    rw [Rat.natCast_mul,← Rat.intCast_natCast q.natAbs,neg,Rat.intCast_neg,Rat.intCast_neg]
    grind

theorem Minors.pivot (a : Minors d b n (f::fs) (p::xs)) (pd : 0 < d)
    (ne : f p ≠ 0) : ∃ c, Minors d c n (fs.map (shear f p)) xs := by
  obtain ⟨q,eq,le⟩ := a.entry List.mem_cons_self List.mem_cons_self
  have nz : 0 < q.natAbs := by
    have hp := Rat.natCast_pos.mpr (Nat.mul_pos a.pos pd)
    apply Int.natAbs_pos.mpr
    intro zero
    rw [zero] at eq
    apply ne
    have t := Rat.mul_div_cancel (a := f p) (b := ((b*d:Nat):Rat)) (by grind)
    rw [eq] at t
    simpa [Rat.div_def,Rat.zero_mul] using t.symm
  refine ⟨q.natAbs,nz,le,?_⟩
  intro us su ys sy size cap
  obtain ⟨vs,sv,rfl⟩ := unmap su
  rw [List.length_map] at size cap
  have full := a.fit (f::vs) (List.cons_subset.mpr
    ⟨List.mem_cons_self,fun _ h => List.mem_cons_of_mem _ (sv h)⟩)
    (p::ys) (List.cons_subset.mpr
    ⟨List.mem_cons_self,fun _ h => List.mem_cons_of_mem _ (sy h)⟩)
    (by simp only [List.length_cons,size]) (Nat.succ_le_succ cap)
  rw [det_pivot f p vs ys ne,List.length_cons] at full
  exact cancel_pivot eq full

end KMST.Bit
