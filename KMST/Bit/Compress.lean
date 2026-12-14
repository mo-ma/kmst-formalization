import KMST.Bit.Direction
import KMST.Support.Branch

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The direction does not depend on old history masses. A translation
uses one old mass and the inverse of one entry in this direction.
Consequently the bit bound is additive in the incoming mass precision. -/
namespace KMST.Bit
open Support

variable {α : Type} {fs : List (α → Rat)} {xs : List (Weight α)}
  {ds : List (Move α)} {d m n l : Nat}

theorem shift_word (old : ∀ x ∈ ds, On d n x.item.mass) (fit : Masses m ds) :
    ∃ f, 0 < f ∧ f ≤ 2^m ∧ On (d*f) (n+m) (shift ds) := by
  obtain ⟨b,pos,le,all⟩ := fit
  have h := least_spec (ratios ds)
  unfold shift
  cases eq : least (ratios ds) with
  | none => exact ⟨1,Nat.zero_lt_one,Nat.pow_pos (by decide),.zero _ _⟩
  | some t =>
    rw [eq] at h
    obtain ⟨x,hx,_,rfl⟩ := ratio_iff.mp h.1
    have inv := ((all _ hx).small pos le).inv
    refine ⟨_,(x.mass⁻¹).den_pos,inv.2,?_⟩
    simp only [Option.getD_some,Rat.div_def]
    exact (old _ hx).mul (On.self inv)

theorem slide_bits (before : Masses n xs) (perm : (ds.map Weight.item).Perm xs)
    (fit : Masses m ds) :
    Masses (n+(m+m+1)) (trim (ds.map (slide (shift ds)))) := by
  obtain ⟨d,pos,le,all⟩ := before
  have old (x : Move α) (hx : x ∈ ds) : On d n x.item.mass :=
    all _ (perm.mem_iff.mp (List.mem_map.mpr ⟨_,hx,rfl⟩))
  obtain ⟨f,pf,lf,amount⟩ := shift_word old fit
  obtain ⟨b,pb,lb,direction⟩ := fit
  rw [show n+(m+m+1) = n+m+m+1 by omega]
  refine ⟨d*f*b,Nat.mul_pos (Nat.mul_pos pos pf) pb,?_,?_⟩
  · apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul le lf) lb)
    rw [← Nat.pow_add,← Nat.pow_add];exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
  exact (((old _ hx).widen lf).widen lb).minus (amount.mul (direction _ hx))

def directionBits (m l k : Nat) := stepBits ((m+l)*k) m l * k
def slideBits (m l k : Nat) := directionBits m l k + directionBits m l k + 1

def CoordinatesFit (n : Nat) (fs : List (α → Rat)) (xs : List (Weight α)) :=
  ∃ d, 0 < d ∧ d ≤ 2^n ∧ ∀ f ∈ fs, ∀ x ∈ xs.map Weight.item, On d n (f x)

theorem CoordinatesFit.sub {ys : List (Weight α)} (fit : CoordinatesFit m fs xs)
    (sub : ys.map Weight.item ⊆ xs.map Weight.item) : CoordinatesFit m fs ys := by
  obtain ⟨d,pos,le,h⟩ := fit
  exact ⟨_,pos,le,fun _ hf _ hx => h _ hf _ (sub hx)⟩

theorem step_bits (before : Masses n xs) (fit : CoordinatesFit m fs xs)
    (large : fs.length < xs.length) (len : xs.length ≤ 2^l) :
    Masses (n + slideBits m l fs.length) (step fs xs) := by
  obtain ⟨d,pos,le,h⟩ := fit
  have eq : (axes fs).length = fs.length := List.length_map _
  have enough : (axes fs).length < xs.length := by rw [eq];exact large
  have axesFit (f : Weight α → Rat) (hf : f ∈ axes fs) (x : Weight α) (hx : x ∈ xs) :
      On d m (f x) := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact h _ hg _ (List.mem_map.mpr ⟨_,hx,rfl⟩)
  have dir := direction_bits axesFit pos le enough len
  rw [eq] at dir
  exact slide_bits before (direction_spec enough).1 dir

theorem loop_bits (before : Masses n xs) (fit : CoordinatesFit m fs xs)
    (safe : Safe xs) (len : xs.length ≤ 2^l) (t : Nat) :
    Masses (n + slideBits m l fs.length * t) (loop fs t xs).1 := by
  induction t generalizing n xs with
  | zero => exact before
  | succ t ih =>
    rw [loop]
    split
    · next large =>
      obtain ⟨ok,lt⟩ := step_spec safe large
      rw [Nat.mul_succ,show n+(slideBits m l fs.length*t+slideBits m l fs.length) =
        n+slideBits m l fs.length+slideBits m l fs.length*t by omega]
      exact ih (step_bits before fit large len) (fit.sub ok.sub) ok.safe
        (Nat.le_trans (Nat.le_of_lt lt) len)
    · exact before.mono (Nat.le_add_right _ _)

end KMST.Bit
