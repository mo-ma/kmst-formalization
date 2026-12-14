import KMST.Steiner.Gain

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

variable {price : Request → Rat} {z : Nat → Bool} {a b : Wire}

def delta (price : Request → Rat) (p : List Wire) (A : Net) (e : Wire) :=
  gain price (e :: p) A - gain price p A

theorem delta_nn (nn : ∀ r ∈ A, 0 ≤ price r) (p : List Wire) (e : Wire) :
    0 ≤ delta price p A e := by
  have := gain_mono nn (List.subset_cons_of_subset e (List.Subset.refl p))
  unfold delta
  grind

theorem delta_zero (t : Tied p e) (price : Request → Rat) (A : Net) :
    delta price p A e = 0 := by
  rw [delta,gain_fixed _ _ t,Rat.sub_self]

theorem first_tie (no : ¬ Tied p e) (now : Tied (r.link :: p) e)
    (price : Request → Rat) (A : Net) : delta price p (r :: A) e = price r := by
  have fresh : ¬ Tied p r.link := fun h => no (fun z hz => now z (same_cons.mpr ⟨h z hz,hz⟩))
  rw [delta,gain,gain,gain_flip price A p r.link e,gain_fixed _ _ now,
    if_pos (now.swap no),if_neg fresh]
  grind

theorem delta_step (later : ¬ Tied (r.link :: p) e)
    (price : Request → Rat) (A : Net) : delta price p (r :: A) e = delta price (r.link :: p) A e := by
  have same : Tied (e :: p) r.link ↔ Tied p r.link := by
    refine ⟨fun t => Classical.byContradiction (fun h => later (t.swap h)),fun h =>
      h.more (List.subset_cons_of_subset e (List.Subset.refl p))⟩
  rw [delta,gain,gain,gain_flip price A p r.link e,delta]
  simp only [same]
  grind

theorem suffices_later (t : Tied ((r :: A).map Request.link ++ p) e) :
    Tied (A.map Request.link ++ r.link :: p) e := by
  refine t.more ?_
  simp only [List.map_cons,List.cons_append]
  intro a ha
  simp only [List.mem_cons,List.mem_append] at *
  grind

theorem floor_delta {x : Rat} (lower : ∀ r ∈ A, x ≤ price r)
    (no : ¬ Tied p e) (last : Tied (A.map Request.link ++ p) e) :
    x ≤ delta price p A e := by
  induction A generalizing p with
  | nil => exact (no last).elim
  | cons r A ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp lower
    by_cases t : Tied (r.link :: p) e
    · rw [first_tie no t];exact head
    rw [delta_step t]
    exact ih tail t (suffices_later last)

/-- An extra link is worth its first connection price. Preconnecting more
pairs can only make that price smaller. -/
theorem diminishing (nn : ∀ r ∈ A, 0 ≤ price r) (ord : Ordered price A) (inc : p ⊆ q)
    (last : Tied (A.map Request.link ++ p) e) :
    delta price q A e ≤ delta price p A e := by
  induction A generalizing p q with
  | nil => exact Rat.le_refl
  | cons r A ih =>
    by_cases first : Tied q e
    · rw [delta_zero first]
      exact delta_nn nn _ _
    have no : ¬ Tied p e := fun h => first (h.more inc)
    obtain ⟨hn,tn⟩ := List.forall_mem_cons.mp nn
    obtain ⟨lo,tail⟩ := List.pairwise_cons.mp ord
    have next := suffices_later last
    have sub := List.cons_subset_cons r.link inc
    by_cases t : Tied (r.link :: q) e
    · rw [first_tie first t]
      exact floor_delta (List.forall_mem_cons.mpr ⟨Rat.le_refl,lo⟩) no last
    rw [delta_step t,delta_step (r := r) (p := p) (fun h => t (h.more sub))]
    exact ih tn tail sub next

end KMST.Steiner
