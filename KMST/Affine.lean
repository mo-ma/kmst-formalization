import KMST.Boundary
import KMST.Growth.Scale

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Weak linear comparisons for a trace closure. Constant comparisons
are checked by the endpoint witness. Positive and negative slopes
generate lower and upper cuts respectively. -/
namespace KMST.Search

structure Form where
  base : Rat
  slope : Rat
  deriving Repr

def Form.eval (f : Form) (x : Rat) := f.base + f.slope*x
def Form.root (f : Form) := -f.base / f.slope

def Form.cut (f : Form) : Option Cut :=
  if f.slope = 0 then none
  else if 0 < f.slope then some (.lower f.root) else some (.upper f.root)

def Form.Sized (f : Form) (J : Nat) :=
  ∃ D : Nat, 0 < D ∧ Scaled D f.base ∧
    ∃ m : Int, f.slope * (D : Rat) = m ∧ m.natAbs ≤ 2^J

def weak (fs : List Form) (x : Rat) := ∀ f ∈ fs, 0 ≤ f.eval x

variable {x y : Rat} {J : Nat} {f : Form} {c : Cut} {fs : List Form}

theorem Form.root_eq (ne : f.slope ≠ 0) : f.root * f.slope = -f.base :=
  Rat.div_mul_cancel ne

theorem Form.cut_iff (hc : f.cut = some c) : c.holds x ↔ 0 ≤ f.eval x := by
  unfold Form.cut at hc
  split at hc
  · contradiction
  · next ne =>
    have eq := Form.root_eq ne
    split at hc
    · next pos =>
      cases hc
      change f.root ≤ x ↔ 0 ≤ f.base + f.slope*x
      constructor
      · intro le
        have := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt pos)
        grind
      · intro le
        apply Rat.le_of_mul_le_mul_right _ pos
        grind
    · next neg =>
      cases hc
      change x ≤ f.root ↔ 0 ≤ f.base + f.slope*x
      have pos : 0 < -f.slope := by grind
      constructor
      · intro le
        have := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt pos)
        grind
      · intro le
        apply Rat.le_of_mul_le_mul_right _ pos
        grind

theorem Form.endpoint (hc : f.cut = some c) :
    c.atPoint = f.root ∧ f.slope ≠ 0 := by
  unfold Form.cut at hc
  split at hc
  · contradiction
  · next ne => split at hc <;> cases hc <;> exact ⟨rfl,ne⟩

theorem boundary_int {m a : Int} (hx : 0 ≤ x) (pos : 0 < m) (bound : m.natAbs ≤ 2^J)
    (eq : x * (m : Rat) = a) : Boundary J x := by
  have hm : 0 ≤ (m : Rat) := Rat.intCast_nonneg.mpr (by omega)
  have ha : 0 ≤ a := Rat.intCast_nonneg.mp (eq ▸ Rat.mul_nonneg hx hm)
  refine ⟨a.natAbs,m.natAbs,Int.natAbs_pos.mpr (by omega),bound,?_⟩
  rw [← Rat.intCast_natCast,← Rat.intCast_natCast a.natAbs,
    Int.natAbs_of_nonneg (show 0 ≤ m by omega),Int.natAbs_of_nonneg ha]
  exact eq

theorem Form.boundary (sized : f.Sized J) (ne : f.slope ≠ 0) (nonneg : 0 ≤ f.root) :
    Boundary J f.root := by
  obtain ⟨D,pos,⟨a,base⟩,m,slope,small⟩ := sized
  have nz : m ≠ 0 := by
    intro zero
    rw [zero] at slope
    have hd := Rat.natCast_pos.mpr pos
    apply ne
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_right _ hd;grind
    · apply Rat.le_of_mul_le_mul_right _ hd;grind
  have eq : f.root * (m : Rat) = -(a : Rat) := by
    rw [← slope,← Rat.mul_assoc,Form.root_eq ne,Rat.neg_mul,base]
  by_cases h : 0 < m
  · exact boundary_int (a := -a) nonneg h small (by rw [Rat.intCast_neg];exact eq)
  · exact boundary_int (m := -m) (a := a) nonneg (by omega) (by simpa using small)
      (by rw [Rat.intCast_neg,Rat.mul_neg,eq];grind)

theorem cut_bounds (sized : ∀ g ∈ fs, Form.Sized g J) :
    Bounded J (fs.filterMap Form.cut) := by
  intro cut mem lo _
  obtain ⟨g,hg,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨pt,ne⟩ := Form.endpoint eq
  rw [pt] at lo ⊢
  exact Form.boundary (sized g hg) ne lo

theorem weak_iff (ok : weak fs y) : Satisfies (fs.filterMap Form.cut) x ↔ weak fs x := by
  constructor
  · intro sat g hg
    cases eq : g.cut with
    | none =>
      have zero : g.slope = 0 := by
        unfold Form.cut at eq
        split at eq
        · assumption
        · split at eq <;> contradiction
      simpa [Form.eval,zero,Rat.zero_mul] using ok g hg
    | some c => exact (Form.cut_iff eq).mp (sat _ (List.mem_filterMap.mpr ⟨g,hg,eq⟩))
  · intro h c hc
    obtain ⟨g,hg,eq⟩ := List.mem_filterMap.mp hc
    exact (Form.cut_iff eq).mpr (h g hg)

def intersect (r : Result) (right : List Form) := raiseTo r.lo (right.filterMap Form.cut)

theorem intersect_spec {ask : Query} {M n cost : Nat} {r : Result}
    {left right : List Form} (search : Invariant ask (rounds M n) cost 0 1 r)
    (low : weak left r.lo) (high : weak right r.hi)
    (a : ∀ f ∈ left, f.Sized (bits M n)) (b : ∀ f ∈ right, f.Sized (bits M n)) :
    let z := intersect r right
    r.lo ≤ z.1 ∧ z.1 ≤ r.hi ∧ weak left z.1 ∧ weak right z.1 ∧ z.2 ≤ right.length := by
  obtain ⟨lo,hi,l,h,len⟩ := limiting_point search ((weak_iff low).mpr low)
    ((weak_iff high).mpr high) (cut_bounds a) (cut_bounds b)
  exact ⟨lo,hi,(weak_iff low).mp l,(weak_iff high).mp h,
    Nat.le_trans (Nat.le_of_eq len) (List.length_filterMap_le _ _)⟩

end KMST.Search
