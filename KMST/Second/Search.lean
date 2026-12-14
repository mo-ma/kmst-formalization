import KMST.Purchase.Certify

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Simultaneous bisection for two fixed graphs at a common price.
The oracle chooses its graph using only the ordinary lower bound. -/
namespace KMST.Second
open Search Growth Param First

def line (mu B : Rat) : Form := ⟨mu,upper B - mu⟩

def selected (i j : Input) (B : Rat) (k : Nat) (x : Rat) :=
  let p := line i.price B
  let a := point i p x
  if threshold explicit B ≤ First.value a k then point j p x else a

def ask (i j : Input) (B : Rat) (k : Nat) : Query := fun x =>
  let p := line i.price B
  (decide (k ≤ size (selected i j B k x)),work (point i p x) + work (point j p x))

def prec (i j : Input) (B : Rat) :=
  let p := line i.price B
  precision i p (cutoff B) + precision j p (cutoff B)

def system (i j : Input) (B : Rat) (k : Nat) (x : Rat) :=
  let p := line i.price B
  rows x (tests i p (cutoff B) k x) ++ rows x (tests j p (cutoff B) k x)

def bracket (i j : Input) (B : Rat) (k : Nat) :=
  bisect (ask i j B k) (rounds (prec i j B) i.G.n) 0 1

def boundary (i j : Input) (B : Rat) (k : Nat) (r : Search.Result) :=
  (intersect r (system i j B k r.hi)).1

variable {i j : Input} {B C mu x z : Rat} {k : Nat} {r : Search.Result}

theorem line_start (mu B : Rat) : (line mu B).eval 0 = mu := by
  simp [Form.eval,line,Rat.mul_zero,Rat.add_zero]

theorem line_end (mu B : Rat) : (line mu B).eval 1 = upper B := by
  simp only [Form.eval,line];grind

theorem line_ge (cap : mu ≤ upper B) (nn : 0 ≤ x) : mu ≤ (line mu B).eval x := by
  have := Rat.mul_nonneg (show 0 ≤ upper B - mu by grind) nn
  simp only [line,Form.eval];grind

theorem at_start (i : Input) (B : Rat) : point i (line i.price B) 0 = i := by
  simp [point,line_start,i.priceNonneg]

theorem widen {f : Form} {M N n : Nat} (h : f.Sized (Search.bits M n)) (le : M ≤ N) :
    f.Sized (Search.bits N n) := by
  obtain ⟨D,pos,base,u,eq,sm⟩ := h
  have cap : Search.bits M n ≤ Search.bits N n := Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by omega : M+n+1 ≤ N+n+1) _)
  exact ⟨D,pos,base,u,eq,Nat.le_trans sm (Nat.pow_le_pow_right (by decide) cap)⟩

theorem system_size (same : j.G.n = i.G.n) (B : Rat) (k : Nat) (x : Rat) :
    ∀ f ∈ system i j B k x, f.Sized (Search.bits (prec i j B) i.G.n) := by
  intro f hf
  let p := line i.price B
  rcases List.mem_append.mp hf with left|right
  · exact widen (tests_sized (input_room i p (cutoff B)) k x _ left) (Nat.le_add_right _ _)
  · have sz := tests_sized (input_room j p (cutoff B)) k x _ right
    rw [same] at sz
    exact widen sz (Nat.le_add_left _ _)

theorem system_weak (i j : Input) (B : Rat) (k : Nat) (x : Rat) :
    weak (system i j B k x) x :=
  List.forall_mem_append.mpr ⟨constraints _ _,constraints _ _⟩

structure Setup (i j : Input) (B C : Rat) (k : Nat) : Prop where
  same : j.G.n = i.G.n
  ordinary : Connected i.G
  bought : Connected j.G
  old : i.fixed ⊆ i.vertices
  new : j.fixed ⊆ j.vertices
  shortOld : Short i (rho explicit B)
  shortNew : Short j (rho explicit B)
  guess : Guess explicit B C
  positive : 0 < C
  room : k ≤ i.G.n
  cap : i.price ≤ upper B
  equal : j.price = i.price
  start : threshold explicit B ≤ First.value i k
  small : size j < k

theorem Setup.spec (h : Setup i j B C k) :
    Search.Invariant (ask i j B k) (rounds (prec i j B) i.G.n) (6*i.G.n) 0 1
      (bracket i j B k) := by
  apply (locate _ _ _ _ ?_ ?_ ?_).1
  · intro x _ _
    let p := line i.price B
    have a : work (point i p x) ≤ 3*i.G.n :=
      run_work (i := point i p x) h.ordinary h.old
    have b : work (point j p x) ≤ 3*j.G.n :=
      run_work (i := point j p x) h.bought h.new
    rw [h.same] at b
    exact Nat.le_trans (Nat.add_le_add a b) (by omega)
  · have eq : point j (line i.price B) 0 = j := by rw [← h.equal,at_start]
    simp only [ask,selected,at_start,if_pos h.start,eq,decide_eq_false_iff_not]
    exact Nat.not_le.mpr h.small
  · have high := cap_above h.guess h.positive
    have nn := (h.guess.errors parameters_valid).1
    have val (a : Input) : (point a (line i.price B) 1).price = upper B := by
      simp [point,line_end,show 0 ≤ upper B by grind]
    have old := (high_prune (i := point i (line i.price B) 1) h.shortOld
      (by rw [val];exact high)).2
    have new := (high_prune (i := point j (line i.price B) 1) h.shortNew
      (by rw [val];exact high)).2
    simp only [ask,selected,decide_eq_true_eq,size]
    split
    · rw [new];exact h.same.symm ▸ h.room
    · rw [old];exact h.room

end KMST.Second
