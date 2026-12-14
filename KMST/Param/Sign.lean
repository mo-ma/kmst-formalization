import KMST.Affine

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Sign tests on affine quantities. An equality contributes both
orientations. Every point on the open segment from a weak solution
towards the sample replays all strict tests and all ties. -/
namespace KMST.Search

def Form.constant (a : Rat) : Form := ⟨a,0⟩
def Form.neg (f : Form) : Form := ⟨-f.base,-f.slope⟩
def Form.plus (f g : Form) : Form := ⟨f.base + g.base,f.slope + g.slope⟩
def Form.minus (f g : Form) : Form := ⟨f.base - g.base,f.slope - g.slope⟩
def Form.half (f : Form) : Form := ⟨f.base/2,f.slope/2⟩
def Form.times (f : Form) (n : Nat) : Form := ⟨f.base*n,f.slope*n⟩

variable {x y z t : Rat} {f g : Form} {fs gs : List Form}

@[simp] theorem eval_constant (a x : Rat) : (Form.constant a).eval x = a := by
  unfold Form.constant Form.eval;simp [Rat.zero_mul,Rat.add_zero]
@[simp] theorem eval_neg (f : Form) (x : Rat) : f.neg.eval x = -f.eval x := by
  simp only [Form.eval,Form.neg];grind
@[simp] theorem eval_plus (f g : Form) (x : Rat) :
    (f.plus g).eval x = f.eval x + g.eval x := by
  simp only [Form.eval,Form.plus];grind
@[simp] theorem eval_minus (f g : Form) (x : Rat) :
    (f.minus g).eval x = f.eval x - g.eval x := by
  simp only [Form.eval,Form.minus];grind
@[simp] theorem eval_half (f : Form) (x : Rat) : f.half.eval x = f.eval x / 2 := by
  simp only [Form.eval,Form.half];grind
@[simp] theorem eval_times (f : Form) (n : Nat) (x : Rat) :
    (f.times n).eval x = f.eval x * n := by
  simp only [Form.eval,Form.times];grind

def Same (a b : Rat) := (0 < a ↔ 0 < b) ∧ (a = 0 ↔ b = 0)
def Stable (fs : List Form) (x y : Rat) := ∀ f ∈ fs, Same (f.eval x) (f.eval y)
def formsFor (x : Rat) (f : Form) : List Form :=
  if f.eval x = 0 then [f,f.neg] else if 0 < f.eval x then [f] else [f.neg]
def rows (x : Rat) (fs : List Form) := fs.flatMap (formsFor x)
def mix (x z t : Rat) := (1-t)*z + t*x

theorem Same.le (h : Same x y) : 0 ≤ x ↔ 0 ≤ y := by unfold Same at h;grind
theorem Same.refl (x : Rat) : Same x x := ⟨Iff.rfl,Iff.rfl⟩
theorem Same.half (h : Same x y) : Same (x/2) (y/2) := by unfold Same at *;grind

theorem stable_append : Stable (fs ++ gs) x y ↔ Stable fs x y ∧ Stable gs x y := by
  simp only [Stable,List.forall_mem_append]

theorem mix_eval (f : Form) (x z t : Rat) :
    f.eval (mix x z t) = (1-t)*f.eval z + t*f.eval x := by
  simp only [Form.eval,mix];grind

theorem constraints (x : Rat) (fs : List Form) : weak (rows x fs) x := by
  intro a ha
  obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp ha
  unfold formsFor at hg
  split at hg
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl <;> grind [eval_neg]
  · split at hg <;> simp only [List.mem_singleton] at hg <;> subst a <;>
      grind [eval_neg]

theorem weak_sign (ok : weak (rows x fs) z) (hf : f ∈ fs) :
    (0 ≤ f.eval x → 0 ≤ f.eval z) ∧ (f.eval x ≤ 0 → f.eval z ≤ 0) := by
  have all : ∀ a ∈ formsFor x f, 0 ≤ a.eval z :=
    fun _ ha => ok _ (List.mem_flatMap.mpr ⟨f,hf,ha⟩)
  unfold formsFor at all
  split at all
  · simp at all;grind
  · split at all <;> simp at all <;> grind

theorem replay_signs (ok : weak (rows x fs) z) (pos : 0 < t) (le : t ≤ 1) :
    Stable fs x (mix x z t) := by
  intro f hf
  obtain ⟨p,q⟩ := weak_sign ok hf
  have nt : 0 ≤ 1-t := by grind
  rw [mix_eval]
  unfold Same
  by_cases h : 0 < f.eval x
  · have := Rat.mul_pos pos h
    have := Rat.mul_nonneg nt (p (Rat.le_of_lt h))
    grind
  · by_cases h' : f.eval x < 0
    · have := Rat.mul_pos pos (show 0 < -f.eval x by grind)
      have := Rat.mul_nonneg nt (show 0 ≤ -f.eval z by have := q (Rat.le_of_lt h');grind)
      grind
    · have := p (by grind);have := q (by grind);grind

theorem rows_length (x : Rat) (fs : List Form) : (rows x fs).length ≤ 2 * fs.length := by
  unfold rows
  induction fs with
  | nil => simp
  | cons a fs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have le : (formsFor x a).length ≤ 2 := by unfold formsFor;split; simp;split <;> simp
    omega

theorem Form.Sized.neg {J : Nat} (h : f.Sized J) : f.neg.Sized J := by
  obtain ⟨D,pos,⟨u,hu⟩,v,hv,le⟩ := h
  exact ⟨D,pos,⟨-u,by simp [Form.neg,Rat.neg_mul,hu,Rat.intCast_neg]⟩,-v,
    by simp [Form.neg,Rat.neg_mul,hv,Rat.intCast_neg],by simpa using le⟩

theorem rows_sized {J : Nat} (x : Rat) (ok : ∀ f ∈ fs, f.Sized J) :
    ∀ f ∈ rows x fs, f.Sized J := by
  intro f hf
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp hf
  have either : f = g ∨ f = g.neg := by
    unfold formsFor at h
    split at h
    · simpa using h
    · split at h <;> simp at h <;> grind
  rcases either with rfl|rfl
  · exact ok _ hg
  · exact (ok _ hg).neg

end KMST.Search
