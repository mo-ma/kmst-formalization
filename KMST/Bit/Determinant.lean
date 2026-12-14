import KMST.Bit.Alternating

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Determinants and the pivot identity used by support reduction. -/
namespace KMST.Bit

variable {α β : Type}

def det : List (α → Rat) → List α → Rat
  | [], xs => if xs.isEmpty then 1 else 0
  | f::fs, xs => alt xs (fun x ys => f x * det fs ys)

theorem det_map (fs : List (β → Rat)) (xs : List α) (h : α → β) :
    det (fs.map (fun f x => f (h x))) xs = det fs (xs.map h) := by
  induction fs generalizing xs with
  | nil => cases xs <;> rfl
  | cons f fs ih =>
    rw [List.map_cons,det,det,alt_map]
    simp only [ih]

theorem det_swap (f g : α → Rat) (fs : List (α → Rat)) (xs : List α) :
    det (f::g::fs) xs + det (g::f::fs) xs = 0 := by
  have expand (f g : α → Rat) : det (f::g::fs) xs =
      alt xs (fun x ys => alt ys (fun y zs => f x * (g y * det fs zs))) := by
    simp only [det,alt_mul]
  rw [expand,expand,← alt_add]
  simp only [← alt_add]
  apply alt_cancel xs (fun x y zs =>
    f x * (g y * det fs zs) + g x * (f y * det fs zs))
  intros;grind

theorem det_duplicate (f : α → Rat) (us vs : List (α → Rat)) (xs : List α) :
    det (f :: (us ++ f::vs)) xs = 0 := by
  induction us generalizing xs with
  | nil =>
    rw [List.nil_append]
    have := det_swap f f vs xs
    grind
  | cons g us ih =>
    have zero : det (g::f::(us ++ f::vs)) xs = 0 := by
      rw [det]
      simp only [ih,Rat.mul_zero,alt_zero]
    rw [List.cons_append]
    have := det_swap f g (us ++ f::vs) xs
    grind

theorem det_linear (us vs : List (α → Rat)) (xs : List α) (f g : α → Rat) (c : Rat) :
    det (us ++ (fun x => f x - c*g x)::vs) xs =
    det (us ++ f::vs) xs - c * det (us ++ g::vs) xs := by
  induction us generalizing xs with
  | nil =>
    simp only [List.nil_append,det]
    rw [← alt_mul,← alt_sub]
    apply congrArg (alt xs)
    funext x ys;grind
  | cons a us ih =>
    simp only [List.cons_append,det,ih]
    rw [← alt_mul,← alt_sub]
    apply congrArg (alt xs)
    funext x ys;grind

def shear (f : α → Rat) (p : α) (g : α → Rat) (x : α) :=
  g x - g p / f p * f x

theorem det_shear (f : α → Rat) (p : α) (us vs : List (α → Rat)) (xs : List α) :
    det (f :: (us ++ vs.map (shear f p))) xs = det (f :: (us ++ vs)) xs := by
  induction vs generalizing us with
  | nil => rfl
  | cons g vs ih =>
    rw [List.map_cons]
    have eq := det_linear (f::us) (vs.map (shear f p)) xs g f (g p / f p)
    simp only [List.cons_append,det_duplicate,Rat.mul_zero] at eq
    have tail := ih (us ++ [g])
    simp only [List.append_assoc,List.singleton_append] at tail
    unfold shear at *
    grind

theorem det_zero_column (fs : List (α → Rat)) (p : α) (xs : List α)
    (zero : ∀ f ∈ fs, f p = 0) : det fs (p::xs) = 0 := by
  induction fs generalizing xs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp zero
    rw [det,alt]
    simp only [a,Rat.zero_mul,ih _ b,Rat.mul_zero,alt_zero]
    grind

theorem det_pivot (f : α → Rat) (p : α) (fs : List (α → Rat)) (xs : List α) (ne : f p ≠ 0) :
    det (f::fs) (p::xs) = f p * det (fs.map (shear f p)) xs := by
  have zero : ∀ g ∈ fs.map (shear f p), g p = 0 := by
    intro g hg
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
    rw [shear,Rat.div_mul_cancel ne]
    grind
  have eq := det_shear f p [] fs (p::xs)
  simp only [List.nil_append] at eq
  rw [← eq,det,alt]
  simp only [det_zero_column _ _ _ zero,Rat.mul_zero,alt_zero]
  grind

theorem det_single (f : α → Rat) (x : α) : det [f] [x] = f x := by
  simp only [det,alt,List.isEmpty_nil,↓reduceIte,Rat.mul_one];grind

theorem det_bound {fs : List (α → Rat)} {xs : List α} {d n m : Nat}
    (fit : ∀ f ∈ fs, ∀ x ∈ xs, On d n (f x))
    (size : fs.length = xs.length) (len : xs.length ≤ 2^m) :
    On (d^xs.length) ((n+m)*xs.length) (det fs xs) := by
  induction fs generalizing xs with
  | nil =>
    have empty : xs = [] := List.eq_nil_of_length_eq_zero size.symm
    subst xs
    exact Param.Word.self 1
  | cons f fs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp fit
    rw [List.length_cons] at size
    rw [det,← size,Nat.pow_succ,Nat.mul_succ,Nat.mul_comm _ d,
      show (n+m)*fs.length+(n+m) = n+(n+m)*fs.length+m by omega]
    unfold On
    rw [Nat.pow_add _ _ m]
    refine Param.Word.mono (alt_word (B := 2^(n+(n+m)*fs.length)) ?_)
      (Nat.mul_le_mul_left _ len)
    intro x hx ys sub hy
    have eq : ys.length = fs.length := by omega
    have rest := ih (xs := ys) (fun g hg y h => b _ hg _ (sub h)) eq.symm (by omega)
    rw [eq] at rest
    exact (a _ hx).mul rest

end KMST.Bit
