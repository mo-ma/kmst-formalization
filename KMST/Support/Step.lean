import KMST.Support.Kernel

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Move probabilities in the computed direction until some row
reaches zero. Histories are opaque and may be repeated. -/
namespace KMST.Support
open Growth

variable {α : Type}
abbrev Move (α : Type) := Weight (Weight α)

def Safe (xs : List (Weight α)) := ∀ a ∈ xs, 0 ≤ a.mass

def least : List Rat → Option Rat
  | [] => none
  | x::xs =>
    match least xs with
    | none => some x
    | some y => if x ≤ y then some x else some y

theorem least_spec (xs : List Rat) :
    match least xs with
    | none => xs = []
    | some t => t ∈ xs ∧ ∀ u ∈ xs, t ≤ u := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [least]
    cases eq : least xs with
    | none =>
      rw [eq] at ih
      exact ⟨List.mem_cons_self,List.forall_mem_cons.mpr ⟨Rat.le_refl,by rw [ih];simp⟩⟩
    | some y =>
      rw [eq] at ih
      obtain ⟨hy,h⟩ := ih
      by_cases le : x ≤ y
      · simp only [if_pos le]
        exact ⟨List.mem_cons_self,List.forall_mem_cons.mpr ⟨Rat.le_refl,
          fun _ hu => Rat.le_trans le (h _ hu)⟩⟩
      · simp only [if_neg le]
        exact ⟨List.mem_cons_of_mem _ hy,List.forall_mem_cons.mpr ⟨by grind,h⟩⟩

def ratios (ds : List (Move α)) :=
  (ds.filter (fun d => decide (0 < d.mass))).map (fun d => d.item.mass / d.mass)

def shift (ds : List (Move α)) := (least (ratios ds)).getD 0

def slide (t : Rat) (d : Move α) : Weight α :=
  ⟨d.item.item,d.item.mass - t*d.mass⟩

theorem ratio_iff {ds : List (Move α)} {t : Rat} :
    t ∈ ratios ds ↔ ∃ d ∈ ds, 0 < d.mass ∧ d.item.mass / d.mass = t := by
  simp [ratios,and_assoc]

theorem shift_spec {ds : List (Move α)} (safe : Safe (ds.map Weight.item))
    (pos : ∃ d ∈ ds, 0 < d.mass) :
    let t := shift ds
    Safe (ds.map (slide t)) ∧ ∃ a ∈ ds.map (slide t), a.mass = 0 := by
  have h := least_spec (ratios ds)
  unfold shift
  cases eq : least (ratios ds) with
  | none =>
    rw [eq] at h
    obtain ⟨d,hd,hp⟩ := pos
    have := ratio_iff.mpr ⟨d,hd,hp,rfl⟩
    rw [show ratios ds = [] from h] at this
    contradiction
  | some t =>
    rw [eq] at h
    obtain ⟨mem,le⟩ := h
    obtain ⟨p,hp,positive,hit⟩ := ratio_iff.mp mem
    have nn (d : Move α) (hd : d ∈ ds) : 0 ≤ d.item.mass :=
      safe _ (List.mem_map.mpr ⟨_,hd,rfl⟩)
    have key : t * p.mass = p.item.mass := by rw [← hit];exact Rat.div_mul_cancel (by grind)
    have lo : 0 ≤ t := Rat.le_of_mul_le_mul_right (by rw [Rat.zero_mul,key];exact nn _ hp) positive
    refine ⟨?_,_,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    · intro a ha
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
      change 0 ≤ d.item.mass - t*d.mass
      by_cases yes : 0 < d.mass
      · have bound := Rat.mul_le_mul_of_nonneg_right
          (le _ (ratio_iff.mpr ⟨_,hd,yes,rfl⟩)) (Rat.le_of_lt yes)
        rw [Rat.div_mul_cancel (by grind)] at bound
        grind
      · have h := Rat.mul_le_mul_of_nonneg_left (show d.mass ≤ 0 by grind) lo
        have := nn d hd
        grind
    · change p.item.mass - t*p.mass = 0
      grind

def trim (xs : List (Weight α)) := xs.filter (fun a => decide (a.mass ≠ 0))

theorem trim_short {xs : List (Weight α)} (zero : ∃ a ∈ xs, a.mass = 0) :
    (trim xs).length < xs.length := by
  induction xs with
  | nil => simp at zero
  | cons x xs ih =>
    by_cases h : x.mass = 0
    · simp only [trim,List.filter_cons,h,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,
        ↓reduceIte,List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · obtain ⟨a,ha,eq⟩ := zero
      have mem := (List.mem_cons.mp ha).resolve_left (by intro e;subst a;contradiction)
      simp only [trim,List.filter_cons,decide_eq_true h,↓reduceIte,List.length_cons]
      exact Nat.succ_lt_succ (ih ⟨_,mem,eq⟩)

theorem trim_avg (xs : List (Weight α)) (f : α → Rat) :
    avg (trim xs) f = avg xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [trim,avg,List.filter_cons,total] at ih ⊢
    split
    · rw [total,ih]
    · rename_i h
      have eq : x.mass = 0 := by simpa using h
      rw [ih,eq,Rat.zero_mul,Rat.zero_add]

theorem slide_avg (ds : List (Move α)) (f : α → Rat) (t : Rat) :
    avg (ds.map (slide t)) f =
      avg (ds.map Weight.item) f - t * avg ds (fun y => f y.item) := by
  induction ds with
  | nil => simp only [List.map_nil,avg,total];grind
  | cons d ds ih =>
    simp only [avg,List.map_cons,total] at ih ⊢
    simp only [slide] at ih ⊢
    grind

def axes (fs : List (α → Rat)) := fs.map (fun f (a : Weight α) => f a.item)

def step (fs : List (α → Rat)) (xs : List (Weight α)) :=
  let ds := direction (axes fs) xs
  trim (ds.map (slide (shift ds)))

structure Preserves (fs : List (α → Rat)) (xs ys : List (Weight α)) : Prop where
  sub : ys.map Weight.item ⊆ xs.map Weight.item
  safe : Safe ys
  agree : ∀ f ∈ fs, avg ys f = avg xs f

theorem step_spec {fs : List (α → Rat)} {xs : List (Weight α)}
    (safe : Safe xs) (large : fs.length < xs.length) :
    Preserves fs xs (step fs xs) ∧ (step fs xs).length < xs.length := by
  let ds := direction (axes fs) xs
  obtain ⟨perm,pos,zero⟩ := direction_spec (fs := axes fs) (xs := xs) (by simpa [axes] using large)
  obtain ⟨after,hit⟩ := shift_spec (fun _ h => safe _ (perm.mem_iff.mp h)) pos
  have lt := trim_short hit
  have len : ds.length = xs.length := by simpa [ds] using perm.length_eq
  refine ⟨⟨?_,fun _ h => after _ (List.mem_filter.mp h).1,?_⟩,?_⟩
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    exact List.mem_map.mpr ⟨d.item,perm.mem_iff.mp (List.mem_map.mpr ⟨_,hd,rfl⟩),rfl⟩
  · intro f hf
    have eq := zero _ (List.mem_map.mpr ⟨f,hf,rfl⟩)
    rw [step,trim_avg,slide_avg,eq,Rat.mul_zero]
    have e : avg (ds.map Weight.item) f = avg xs f := total_perm _ perm
    change avg (ds.map Weight.item) f - 0 = _
    grind
  · rw [List.length_map] at lt
    exact Nat.lt_of_lt_of_eq lt len

end KMST.Support
