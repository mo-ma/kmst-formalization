import KMST.Steiner.Marginal

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

variable {price : Request → Rat} {z : Nat → Bool} {a b : Wire}

def saving (price : Request → Rat) (A B : Net) :=
  gain price (B.map Request.link) A

theorem subadd (nn : ∀ r ∈ A, 0 ≤ price r) (ord : Ordered price A)
    (link : ∀ a ∈ q, Tied (A.map Request.link) a) (p : List Wire) :
    gain price (q ++ p) A ≤ gain price q A + gain price p A := by
  induction q with
  | nil =>
    have h : 0 ≤ gain price [] A := by
      obtain ⟨D,perm,eq⟩ := bill price [] A
      rw [← eq]
      exact total_nonneg (fun r hr => nn r (perm.symm.subset (List.mem_append_right _ hr)))
    rw [List.nil_append]
    grind
  | cons a q ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp link
    have low := diminishing nn ord (show q ⊆ q ++ p from List.subset_append_left _ _)
      (head.more (List.subset_append_left _ q))
    have := ih tail
    unfold delta at low
    rw [List.cons_append]
    grind

theorem full_gain (price : Request → Rat)
    (all : ∀ r ∈ A, Tied p r.link) : gain price p A = total price A := by
  induction A generalizing p with
  | nil => rfl
  | cons r A ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp all
    rw [gain,if_pos head,total,ih (fun x hx => (tail x hx).more
      (List.subset_cons_of_subset r.link (List.Subset.refl p)))]

theorem Good.tied (h : Good G X A) (cov : Covers X B) :
    ∀ r ∈ A, Tied (B.map Request.link) r.link := by
  intro r hr z eq
  obtain ⟨l,t⟩ := mem_pairs.mp (h r hr).1
  exact cov z eq _ l _ t

theorem union_gain {bs : List Net} (nn : ∀ r ∈ A, 0 ≤ price r)
    (ord : Ordered price A) (cov : Covers X A) (blocks : ∀ B ∈ bs, Good G X B) :
    saving price A bs.flatten ≤ total (saving price A) bs + gain price [] A := by
  induction bs with
  | nil => simp only [total,saving,List.flatten_nil,List.map_nil,Rat.zero_add,Rat.le_refl]
  | cons B bs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp blocks
    have h : ∀ e ∈ B.map Request.link, Tied (A.map Request.link) e := by
      intro e he
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
      exact head.tied cov r hr
    have cap := subadd nn ord h (bs.flatten.map Request.link)
    have := ih tail
    simp only [saving,List.flatten_cons,List.map_append,total] at *
    grind

theorem complete_gain {bs : List Net} (nn : ∀ r ∈ A, 0 ≤ price r)
    (ord : Ordered price A) (good : Good G X A) (cov : Covers X A)
    (blocks : ∀ B ∈ bs, Good G X B) (span : Covers X bs.flatten) :
    total price A ≤ total (saving price A) bs + saving price A [] := by
  have bound := union_gain nn ord cov blocks
  have eq : saving price A bs.flatten = total price A := full_gain _ (good.tied span)
  rw [eq] at bound
  exact bound

end KMST.Steiner
