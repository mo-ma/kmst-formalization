import KMST.Bit.Scaled

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Alternating expansion over a list of columns. Entries can repeat
and no equality test on the column type is needed. -/
namespace KMST.Bit
variable {α β : Type}

def alt : List α → (α → List α → Rat) → Rat
  | [],_ => 0
  | x::xs,f => f x xs - alt xs (fun y ys => f y (x::ys))

theorem alt_sub (xs : List α) (f g : α → List α → Rat) :
    alt xs (fun x ys => f x ys - g x ys) = alt xs f - alt xs g := by
  induction xs generalizing f g with
  | nil => simp only [alt];grind
  | cons x xs ih =>
    simp only [alt]
    rw [ih (fun y ys => f y (x::ys)) (fun y ys => g y (x::ys))]
    grind

theorem alt_add (xs : List α) (f g : α → List α → Rat) :
    alt xs (fun x ys => f x ys + g x ys) = alt xs f + alt xs g := by
  induction xs generalizing f g with
  | nil => simp only [alt];grind
  | cons x xs ih =>
    simp only [alt]
    rw [ih (fun y ys => f y (x::ys)) (fun y ys => g y (x::ys))]
    grind

theorem alt_mul (xs : List α) (c : Rat) (f : α → List α → Rat) :
    alt xs (fun x ys => c * f x ys) = c * alt xs f := by
  induction xs generalizing f with
  | nil => simp [alt,Rat.mul_zero]
  | cons x xs ih =>
    simp only [alt]
    rw [ih (fun y ys => f y (x::ys))]
    grind

theorem alt_zero (xs : List α) : alt xs (fun _ _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [alt,ih];grind

theorem alt_map (xs : List α) (h : α → β) (f : β → List β → Rat) :
    alt (xs.map h) f = alt xs (fun x ys => f (h x) (ys.map h)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,alt,ih,alt]
    simp only [List.map_cons]

theorem alt_cancel (xs : List α) (f : α → α → List α → Rat)
    (sym : ∀ x y ys, f x y ys = f y x ys) :
    alt xs (fun x ys => alt ys (f x)) = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    have zero := ih (fun y z zs => f y z (x::zs)) (fun y z zs => sym _ _ _)
    have eq : (fun y ys => f y x ys) = f x := funext fun y => funext fun ys => sym _ _ _
    simp only [alt]
    rw [alt_sub xs (fun y ys => f y x ys)
      (fun y ys => alt ys (fun z zs => f y z (x::zs))),zero,eq]
    grind

theorem alt_word {xs : List α} {D B : Nat} {f : α → List α → Rat}
    (h : ∀ x ∈ xs, ∀ ys ⊆ xs, ys.length+1 = xs.length → Param.Word D B (f x ys)) :
    Param.Word D (B*xs.length) (alt xs f) := by
  induction xs generalizing f with
  | nil => exact Param.Word.zero _ _
  | cons x xs ih =>
    rw [alt,List.length_cons,Nat.mul_succ,Nat.add_comm]
    refine (h x List.mem_cons_self xs (List.subset_cons_of_subset _ (List.Subset.refl _)) rfl).minus ?_
    apply ih
    intro y hy ys sub len
    exact h _ (List.mem_cons_of_mem _ hy) _ (List.cons_subset.mpr
      ⟨List.mem_cons_self,fun _ hu => List.mem_cons_of_mem _ (sub hu)⟩)
      (by simp only [List.length_cons];omega)

end KMST.Bit
