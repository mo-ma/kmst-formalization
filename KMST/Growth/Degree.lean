import KMST.Growth.Intersection

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Double-count incidence in a partition of an unordered tree. For a
nonempty connected part, incident endpoints minus twice the number of
vertices equals its boundary degree minus two. These differences sum to
minus two over the partition, including parts disjoint from the tree. -/
namespace KMST.Growth

variable {α β : Type}

theorem total_congr {f g : α → Rat} {xs : List α} (eq : ∀ x ∈ xs, f x = g x) :
    total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp eq
    rw [total,total,a,ih b]

theorem total_zero {f : α → Rat} {xs : List α} (eq : ∀ x ∈ xs, f x = 0) :
    total f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp eq
    rw [total,a,ih b,Rat.add_zero]

theorem total_nonneg {f : α → Rat} {xs : List α} (pos : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ total f xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp pos
    rw [total]; have := ih b; grind

theorem total_map (f : β → Rat) (g : α → β) (xs : List α) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,total,ih,total]

theorem total_add (f g : α → Rat) (xs : List α) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp [total,Rat.add_zero]
  | cons x xs ih => simp only [total,ih];grind

theorem total_sub (f g : α → Rat) (xs : List α) :
    total (fun x => f x - g x) xs = total f xs - total g xs := by
  induction xs with
  | nil => simp only [total];grind
  | cons x xs ih => simp only [total,ih];grind

theorem total_mul (c : Rat) (f : α → Rat) (xs : List α) :
    total (fun x => c * f x) xs = c * total f xs := by
  induction xs with
  | nil => simp [total,Rat.mul_zero]
  | cons x xs ih => simp only [total,ih,Rat.mul_add]

def bit (a : Bool) : Rat := if a then 1 else 0

theorem total_bit (p : α → Bool) (xs : List α) :
    total (fun x => bit (p x)) xs = (xs.countP p : Rat) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total,ih,List.countP_cons,Rat.natCast_add]
    cases eq : p x <;> simp [bit] <;> grind

theorem count_partition {C : List Nat} (nd : C.Nodup)
    {xs : List α} (label : α → Nat) (valid : ∀ x ∈ xs, label x ∈ C) :
    total (fun c => (xs.countP (fun x => label x == c) : Rat)) C = (xs.length : Rat) := by
  induction xs with
  | nil => exact total_zero (by simp)
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp valid
    have single : total (fun c => bit (label x == c)) C = 1 := by
      rw [total_bit]
      have eq : C.countP (BEq.beq (label x)) = C.countP (fun c => c == label x) := by
        apply List.countP_congr
        intro c _
        simp only [beq_iff_eq]
        exact eq_comm
      rw [eq,← List.count_eq_countP,nd.count,if_pos hx]
      rfl
    have eq (c : Nat) : ((x::xs).countP (fun y => label y == c) : Rat) =
        (xs.countP (fun y => label y == c) : Rat) + bit (label x == c) := by
      rw [List.countP_cons,Rat.natCast_add]
      cases h : label x == c <;> simp [bit]
    simp only [eq,total_add,ih ht,single,List.length_cons,Rat.natCast_add]
    rfl

def imbalanceAt (t : Tree) (S : Nat → Bool) : Rat :=
  (t.edges.countP (fun e => S e.u) : Rat) + (t.edges.countP (fun e => S e.v) : Rat)
    - 2 * (t.vertices.countP S : Rat)

theorem endpoint_count (S : Nat → Bool) (es : List Edge) :
    es.countP (fun e => S e.u) + es.countP (fun e => S e.v) =
    degree S es + 2 * es.countP (internal S) := by
  unfold degree
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.countP_cons]
    cases hu : S e.u <;> cases hv : S e.v <;> simp [internal,hu,hv] at * <;> omega

variable {t : Tree} {G : Graph} {S : Nat → Bool}

theorem degree_identity (h : Unordered G t) (j : Joined t S) :
    (degree S t.edges : Rat) = imbalanceAt t S + 2 * bit (t.vertices.any S) := by
  have eq := congrArg (fun n : Nat => (n : Rat)) (endpoint_count S t.edges)
  simp only [Rat.natCast_add,Rat.natCast_mul] at eq
  unfold imbalanceAt
  by_cases hit : t.vertices.any S = true
  · have pos := List.countP_pos_iff.mpr (List.any_eq_true.mp hit)
    have := h.sparse S pos
    unfold Joined at j
    have size : t.vertices.countP S = t.edges.countP (internal S) + 1 := by omega
    rw [size,Rat.natCast_add,hit]
    simp only [bit,if_true];grind
  · have zero := List.countP_eq_zero.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr hit))
    have none : t.edges.countP (internal S) = 0 := by
      apply List.countP_eq_zero.mpr
      intro e he yes
      exact List.countP_eq_zero.mp zero _ (h.ends e he).1 (Bool.and_eq_true_iff.mp yes).1
    rw [none] at eq
    rw [zero,bit,if_neg hit]
    grind

theorem tree_sum (h : Unordered G t) {C : List Nat} (nd : C.Nodup)
    (label : Nat → Nat) (valid : ∀ x ∈ t.vertices, label x ∈ C) :
    total (fun a => imbalanceAt t (fun v => label v == a)) C = -2 := by
  have left := count_partition nd (xs := t.edges) (fun e => label e.u)
    (fun e he => valid _ (h.ends e he).1)
  have right := count_partition nd (xs := t.edges) (fun e => label e.v)
    (fun e he => valid _ (h.ends e he).2)
  have mid := count_partition nd label valid
  unfold imbalanceAt
  rw [total_sub,total_add,total_mul,left,right,mid,← h.count,Rat.natCast_add]
  grind

theorem subset_total {A B : List Nat} {f : Nat → Rat} (a : A.Nodup) (b : B.Nodup)
    (sub : A ⊆ B) (other : ∀ x ∈ B, x ∉ A → 0 ≤ f x) : total f A ≤ total f B := by
  let D := B.filter (fun x => decide (x ∉ A))
  have nd : (A ++ D).Nodup := List.nodup_append.mpr
    ⟨a,b.sublist List.filter_sublist,by
      intro u hu v hv eq
      have n : v ∉ A := of_decide_eq_true (List.mem_filter.mp hv).2
      exact n (eq ▸ hu)⟩
  have perm : B.Perm (A ++ D) := by
    apply List.perm_iff_count.mpr
    intro x
    have iff : x ∈ A ++ D ↔ x ∈ B := by
      simp only [List.mem_append,D,List.mem_filter,decide_eq_true_eq]
      by_cases h : x ∈ A
      · simp [h,sub h]
      · simp [h]
    simp only [b.count,nd.count,iff]
  have le : 0 ≤ total f D := total_nonneg (by
    intro x hx
    obtain ⟨mem,no⟩ := List.mem_filter.mp hx
    exact other x mem (of_decide_eq_true no))
  rw [total_perm f perm,total_append]
  grind

end KMST.Growth
