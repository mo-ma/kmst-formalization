import KMST.Steiner.Relations

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

variable {price : Request → Rat} {z : Nat → Bool} {a b : Wire}

/-- Run Kruskal with the new links already present. The old requests are ordered
by increasing price. Each skipped request releases its entire toll. -/
def gain (price : Request → Rat) (p : List Wire) : Net → Rat
  | [] => 0
  | r :: A =>
    (if Tied p r.link then price r else 0) + gain price (r.link :: p) A

def keep (p : List Wire) : Net → Net
  | [] => []
  | r :: A =>
    let rs := keep (r.link :: p) A
    if Tied p r.link then rs else r :: rs

def Ordered (price : Request → Rat) (A : Net) :=
  A.Pairwise (fun r s => price r ≤ price s)

theorem same_append : Same (p ++ q) z ↔ Same p z ∧ Same q z :=
  List.forall_mem_append

theorem same_map : Same (A.map Request.link) z ↔ ∀ r ∈ A, z r.link.1 = z r.link.2 := by
  simp [Same]

theorem gain_ext (price : Request → Rat) (A : Net)
    (eq : ∀ z, Same p z ↔ Same q z) : gain price p A = gain price q A := by
  induction A generalizing p q with
  | nil => rfl
  | cons r A ih =>
    have t : Tied p r.link ↔ Tied q r.link := by simp only [Tied,Joins,eq]
    rw [gain,gain,ih (p := r.link :: p) (q := r.link :: q) (by simp [same_cons,eq])]
    simp only [t]

theorem gain_flip (price : Request → Rat) (A : Net) (p : List Wire) (a b : Wire) :
    gain price (a :: b :: p) A = gain price (b :: a :: p) A :=
  gain_ext _ _ (fun z => by simp only [same_cons];grind)

theorem gain_fixed (price : Request → Rat) (A : Net) (t : Tied p a) :
    gain price (a :: p) A = gain price p A :=
  gain_ext _ _ (fun z => same_cons.trans ⟨And.right,fun h => ⟨t z h,h⟩⟩)

theorem gain_mono (ok : ∀ r ∈ A, 0 ≤ price r) (inc : p ⊆ q) :
    gain price p A ≤ gain price q A := by
  induction A generalizing p q with
  | nil => exact Rat.le_refl
  | cons r A ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have h := ih tail (List.cons_subset_cons r.link inc)
    rw [gain,gain]
    by_cases t : Tied p r.link
    · rw [if_pos t,if_pos (t.more inc)]
      exact Rat.add_le_add_left.mpr h
    · rw [if_neg t];split <;> grind

theorem preserved (h : Same p z) (ok : Same ((keep p A).map Request.link) z) :
    Same (A.map Request.link) z := by
  induction A generalizing p with
  | nil => simp [Same]
  | cons r A ih =>
    simp only [keep] at ok
    rw [List.map_cons,same_cons]
    split at ok
    · next t =>
      have eq := t z h
      exact ⟨eq,ih (same_cons.mpr ⟨eq,h⟩) ok⟩
    · rw [List.map_cons,same_cons] at ok
      exact ⟨ok.1,ih (same_cons.mpr ⟨ok.1,h⟩) ok.2⟩

theorem bill (price : Request → Rat) (p : List Wire) (A : Net) :
    ∃ C, A.Perm (keep p A ++ C) ∧ total price C = gain price p A := by
  induction A generalizing p with
  | nil => exact ⟨[],.refl _,rfl⟩
  | cons r A ih =>
    obtain ⟨C,perm,paid⟩ := ih (r.link :: p)
    simp only [keep,gain]
    split
    · exact ⟨r :: C,(perm.cons r).trans List.perm_middle.symm,by rw [total,paid]⟩
    · exact ⟨C,perm.cons r,by rw [paid,Rat.zero_add]⟩

end KMST.Steiner
