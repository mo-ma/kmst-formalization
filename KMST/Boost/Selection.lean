import KMST.Boost.Saddle
import KMST.Growth.Degree

namespace KMST.Boost
set_option autoImplicit false

open Growth
local instance : Tuning := numerical
variable {α : Type} {f q : α → Rat} {xs prefix₁ : List α} {x H L b : Rat}

/-- Stable partition by the sign of a linear combination of the gains. -/
def order (f : α → Rat) (xs : List α) :=
  xs.filter (fun i => decide (0 ≤ f i)) ++ xs.filter (fun i => !decide (0 ≤ f i))

theorem perm (f : α → Rat) (xs : List α) : (order f xs).Perm xs :=
  List.filter_append_perm _ _

theorem prefixes (inc : prefix₁ <+: order f xs) :
    0 ≤ total f prefix₁ ∨ total f xs ≤ total f prefix₁ := by
  let pos := xs.filter (fun i => decide (0 ≤ f i))
  let neg := xs.filter (fun i => !decide (0 ≤ f i))
  have hp : pos <+: order f xs := List.prefix_append pos neg
  rcases List.prefix_or_prefix_of_prefix inc hp with below|⟨mid,eq⟩
  · left
    exact total_nonneg (fun _ hx => of_decide_eq_true (List.mem_filter.mp (below.mem hx)).2)
  obtain ⟨tail,ht⟩ := inc
  have endEq : mid ++ tail = neg := by
    rw [← eq,List.append_assoc] at ht
    exact List.append_cancel_left ht
  have nonneg : 0 ≤ total (fun i => 0 - f i) tail := by
    apply total_nonneg
    intro i hi
    have mem : i ∈ neg := endEq ▸ List.mem_append_right mid hi
    have : ¬ 0 ≤ f i := of_decide_eq_false ((Bool.not_eq_true' _).mp (List.mem_filter.mp mem).2)
    grind
  rw [total_sub,total_zero (fun _ _ => rfl)] at nonneg
  right
  rw [← total_perm f (perm f xs),← ht,total_append]
  grind

def untilGain (f : α → Rat) (x : Rat) : List α → List α × List α
  | [] => ([],[])
  | i::is =>
    if x ≤ f i then ([i],is) else
    let p := untilGain f (x-f i) is
    (i::p.1,p.2)

theorem crossing (pos : 0 < x) (enough : x ≤ total f xs) :
    let result := untilGain f x xs
    ∃ pre i, result.1 = pre ++ [i] ∧ pre ++ i::result.2 = xs ∧
      total f pre < x ∧ x ≤ total f result.1 := by
  induction xs generalizing x with
  | nil => rw [total] at enough;grind
  | cons i is ih =>
    rw [total] at enough
    rw [untilGain]
    split
    · exact ⟨[],i,rfl,rfl,pos,by rw [total,total,Rat.add_zero];assumption⟩
    · obtain ⟨pre,q,head,tail,low,high⟩ := ih (x := x-f i) (by grind) (by grind)
      refine ⟨i::pre,q,?_,?_,?_,?_⟩
      · exact congrArg (i :: ·) head
      · exact congrArg (i :: ·) tail
      · rw [total];grind
      · change x ≤ f i + _
        grind

def score (x H : Rat) (f q : α → Rat) (i : α) := x*q i+(H-x)*f i
def select (x H : Rat) (f q : α → Rat) (xs : List α) :=
  untilGain f x (order (score x H f q) xs)

theorem score_total (x H : Rat) (f q : α → Rat) (xs : List α) :
    total (score x H f q) xs = x*total q xs + (H-x)*total f xs := by
  unfold score
  rw [total_add,total_mul,total_mul]

/-- One crossing piece suffices. The proof works even when individual
standalone gains are negative, and never divides by a piece gain. -/
theorem select_spec {loss : Rat} (ok : Saddle x H L b) (full : total f xs = L)
    (overlap : L-(H+b) ≤ total q xs) (size : ∀ i ∈ xs, -loss ≤ q i) :
    let parts := select x H f q xs
    (parts.1 ++ parts.2).Perm xs ∧ x ≤ total f parts.1 ∧ x-loss ≤ H+total q parts.1 := by
  let s := score x H f q
  have pos := ok.pos
  have good : 0 ≤ total s xs := by
    rw [score_total,full]
    have := Rat.mul_le_mul_of_nonneg_left overlap (Rat.le_of_lt pos)
    have := ok.cross
    grind
  have sorted := perm s xs
  have high : x ≤ total f (order s xs) := by
    rw [total_perm f sorted,full];exact Rat.le_of_lt ok.large
  obtain ⟨pre,i,head,tail,low,yes⟩ := crossing pos high
  have inc : pre <+: order s xs := ⟨_,tail⟩
  have okp : 0 ≤ total s pre := (prefixes inc).elim id (Rat.le_trans good)
  rw [score_total] at okp
  have hm := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt low) (show 0 ≤ H-x by have := ok.small;grind)
  have bound : x ≤ H+total q pre := Rat.le_of_mul_le_mul_left (by grind) pos
  have mem : i ∈ order s xs := by rw [← tail];simp
  have pay := size i (sorted.mem_iff.mp mem)
  unfold select
  refine ⟨?_,yes,?_⟩
  · rw [head,List.append_assoc,List.singleton_append,tail];exact sorted
  · rw [head,total_append,total,total];grind

end KMST.Boost
