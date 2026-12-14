import Std

namespace KMST.Test

variable {α : Type} {xs ys : List α} {x : α} {m : Nat}

def words (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | m+1 => [] :: (words xs m).flatMap (fun w => xs.map (fun x => x :: w))

theorem words_iff : ys ∈ words xs m ↔ ys ⊆ xs ∧ ys.length ≤ m := by
  induction m generalizing ys with
  | zero => simp [words];grind
  | succ m ih =>
    cases ys with
    | nil => simp [words]
    | cons y ys =>
      simp [words,ih,List.cons_subset]
      grind

theorem words_size (xs : List α) (m : Nat) :
    (words xs m).length ≤ (xs.length+1)^m := by
  have eq (ws : List (List α)) :
      (ws.flatMap (fun w => xs.map (fun x => x :: w))).length = ws.length * xs.length := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
      omega
  induction m with
  | zero => simp [words]
  | succ m ih =>
    rw [words,List.length_cons,eq,Nat.pow_succ,Nat.mul_succ]
    have := Nat.mul_le_mul_right xs.length ih
    have : 0 < (xs.length+1)^m := Nat.pow_pos (by omega)
    omega

def least (price : α → Rat) : List α → Option α
  | [] => none
  | a :: t =>
    match least price t with
    | none => some a
    | some b => some (if price a ≤ price b then a else b)

theorem least_spec (price : α → Rat) (xs : List α) :
    match least price xs with
    | none => xs = []
    | some a => a ∈ xs ∧ ∀ b ∈ xs, price a ≤ price b := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [least]
    cases eq : least price xs with
    | none => rw [eq] at ih;simp [show xs = [] from ih]
    | some b =>
      rw [eq] at ih
      obtain ⟨mem,best⟩ := ih
      simp only
      split
      · refine ⟨List.mem_cons_self,?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact Rat.le_refl
        · exact Rat.le_trans (by assumption) (best _ hc)
      · refine ⟨List.mem_cons_of_mem _ mem,?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · grind
        · exact best _ hc

theorem least_some {price : α → Rat} (h : least price xs = some x) :
    x ∈ xs ∧ ∀ b ∈ xs, price x ≤ price b := by
  have r := least_spec price xs
  rw [h] at r;exact r

theorem has_least (price : α → Rat) (h : x ∈ xs) :
    ∃ y, least price xs = some y ∧ price y ≤ price x := by
  cases eq : least price xs with
  | none =>
    have r := least_spec price xs
    rw [eq] at r
    rw [show xs = [] from r] at h
    contradiction
  | some y => exact ⟨y,rfl,(least_some eq).2 _ h⟩

end KMST.Test
