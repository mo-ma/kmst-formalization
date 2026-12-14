import KMST.Steiner.Physical

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

def Tied (p : List Wire) (e : Wire) := Joins p e.1 e.2

theorem same_cons {z : Nat → Bool} : Same (e :: p) z ↔ z e.1 = z e.2 ∧ Same p z :=
  List.forall_mem_cons

theorem Tied.more (h : Tied p e) (inc : p ⊆ q) : Tied q e := Joins.more h inc

theorem Tied.here (h : e ∈ p) : Tied p e := fun _ same => same e h

theorem Tied.swap {a : Wire} (new : Tied (a :: p) e) (no : ¬ Tied p e) :
    Tied (e :: p) a := by
  unfold Tied Joins at no
  simp only [Classical.not_forall] at no
  obtain ⟨f,ok,diff⟩ := no
  have split : f a.1 ≠ f a.2 := fun h => diff (new f (same_cons.mpr ⟨h,ok⟩))
  intro g hg
  obtain ⟨eq,free⟩ := same_cons.mp hg
  apply Classical.byContradiction
  intro bad
  have flip : Same (a :: p) (fun i => f i != g i) := by
    have cross : ∀ i j k l : Bool, i ≠ j → k ≠ l → (i != k) = (j != l) := by decide
    refine same_cons.mpr ⟨cross _ _ _ _ split bad,?_⟩
    intro b hb
    simp only [ok b hb,free b hb]
  have cross : ∀ i j k l : Bool, i ≠ j → k = l → (i != k) ≠ (j != l) := by decide
  exact cross _ _ _ _ diff eq (new _ flip)

/-- Process edges from the tail of the list, coalescing two colour classes. -/
def labels : List Wire → Nat → Nat
  | [] => id
  | e :: ps => fun v => if labels ps v = labels ps e.2 then labels ps e.1 else labels ps v

theorem labels_constant (p : List Wire) : ∀ e ∈ p, labels p e.1 = labels p e.2 := by
  induction p with
  | nil => simp
  | cons e p ih =>
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · rw [labels];simp
    · intro b hb
      simp only [labels,ih b hb]

theorem labels_preserve {z : Nat → Bool} (hz : Same p z)
    (eq : labels p u = labels p v) : z u = z v := by
  induction p generalizing u v with
  | nil => exact congrArg z eq
  | cons e p ih =>
    obtain ⟨same,hz⟩ := same_cons.mp hz
    have keep : ∀ {a b}, labels p a = labels p b → z a = z b := fun h => ih hz h
    simp only [labels] at eq
    split at eq <;> split at eq
    · next l r => exact (keep l).trans (keep r).symm
    · next l _ => exact (keep l).trans (same.symm.trans (keep eq))
    · next _ r => exact (keep eq).trans (same.trans (keep r).symm)
    · exact keep eq

theorem tied_iff : Tied p e ↔ labels p e.1 = labels p e.2 := by
  constructor
  · intro h
    have := h (fun i => decide (labels p e.1 = labels p i))
      (fun a ha => by simp only [labels_constant p a ha])
    simpa using this
  · exact fun he _ hz => labels_preserve hz he

instance tiedDec (p : List Wire) (e : Wire) : Decidable (Tied p e) :=
  decidable_of_iff _ tied_iff.symm

end KMST.Steiner
