import KMSTRAM.Map

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

variable {ι α β : Type} {src : ι → List Nat} {x : ι → Data}
  {xs : ι → List α} {e : α → Data}

theorem append_fold (f : α → List β) (l : List α) (r : List β) :
    l.foldl (fun t a => t ++ f a) r = r ++ l.flatMap f := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih => simp [ih]

theorem flat_size {f : α → List β} {l : List α} {m : Nat}
    (cap : ∀ a ∈ l, (f a).length ≤ m) : (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨head,rem⟩ := List.forall_mem_cons.mp cap
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := ih rem
    omega

theorem Bound.flat (cap : Bound src (fun i => (xs i).length))
    (f : ι → α → List β)
    (bound : Bound (fun j : Slots xs => src j.1)
      (fun j => (f j.1 (item xs j)).length)) :
    Bound src (fun i => ((xs i).flatMap (f i)).length) := by
  obtain ⟨p,hp,le⟩ := bound
  have h : Bound src (fun i => p (bits (src i))) := ⟨p,hp,fun _ => Nat.le_refl _⟩
  refine (cap.mul h).mono ?_
  intro i
  apply flat_size
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem ha
  exact le ⟨i,⟨k,hk⟩⟩

theorem Fast.flatMap (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length))
    (d : β → Data) (f : ι → α → List β)
    (bound : Bound (fun j : Slots xs => src j.1)
      (fun j => (f j.1 (item xs j)).length))
    (step : Fast (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (e (item xs j))) (fun j => row d (f j.1 (item xs j)))) :
    Fast src x (fun i => row d ((xs i).flatMap (f i))) := by
  let fn := fun (i : ι) (t : List β) (a : α) => t ++ f i a
  have size : Bound (fun j : Slots xs => src j.1)
      (fun j => (partialFold xs fn (fun _ => []) j.1 j.2.val).length) := by
    refine ((cap.flat f bound).pull (fun j : Slots xs => j.1)).mono ?_
    intro j
    have eq := congrArg (fun l => (List.flatMap (f j.1) l).length)
      (List.take_append_drop j.2.val (xs j.1))
    simp only [List.flatMap_append,List.length_append] at eq
    simp only [partialFold,fn,append_fold,List.nil_append]
    omega
  have fold := h.fold cap (row d) fn (fun _ => []) (Fast.nil _ _ _) (by
    let env := fun j : Slots xs => Data.pair (x j.1)
      (.pair (row d (partialFold xs fn (fun _ => []) j.1 j.2.val)) (e (item xs j)))
    have same := Fast.id (fun j : Slots xs => src j.1) env
    have next := (same.fst.pair same.snd.snd).comp step
    exact same.snd.fst.append size next bound)
  exact fold.congr (by intro i;simp only [fn,append_fold,List.nil_append])

end KMST.RAM
