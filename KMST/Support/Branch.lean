import KMST.Support.Compress

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Split each parent according to its own conditional law, then
compress the resulting distribution. The calculation is independent
of the comparator and preserves each surviving child's full history. -/
namespace KMST.Support
open Growth

variable {α β : Type} {xs : List (Weight α)} {next : α → List (Weight β)}

def scale (t : Rat) (d : Weight β) : Weight β := ⟨d.item,t*d.mass⟩

def branch (next : α → List (Weight β)) (xs : List (Weight α)) :=
  xs.flatMap fun d => (next d.item).map (scale d.mass)

def update (vs : List Nat) (acct : β → Nat → Rat) (next : α → List (Weight β))
    (xs : List (Weight α)) := (compress vs acct (branch next xs)).1

theorem branch_avg (next : α → List (Weight β)) (xs : List (Weight α)) (f : β → Rat) :
    avg (branch next xs) f = avg xs (fun a => avg (next a) f) := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    rw [branch,List.flatMap_cons]
    change total _ (_ ++ branch next xs) = d.mass * avg (next d.item) f + _
    rw [total_append,total_map]
    have eq : total (fun y => (scale d.mass y).mass * f (scale d.mass y).item) (next d.item) =
        d.mass * avg (next d.item) f := by
      simp only [scale,Rat.mul_assoc,total_mul,avg]
    rw [eq];exact congrArg (_ + ·) ih

theorem branch_law (law : Law xs) (laws : ∀ d ∈ xs, Law (next d.item)) :
    Law (branch next xs) := by
  constructor
  · intro a ha
    obtain ⟨d,hd,mem⟩ := List.mem_flatMap.mp ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    exact Rat.mul_nonneg (law.1 d hd) ((laws d hd).1 c hc)
  · rw [← avg_const,branch_avg]
    refine Eq.trans ?_ ((avg_const xs).trans law.2)
    apply avg_congr
    intro a ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    rw [avg_const];exact (laws _ hd).2

theorem branch_size {n : Nat} (bound : ∀ d ∈ xs, (next d.item).length ≤ n) :
    (branch next xs).length ≤ xs.length*n := by
  induction xs with
  | nil => simp [branch]
  | cons d xs ih =>
    obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp bound
    rw [branch,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,
      Nat.add_comm (xs.length*n)]
    exact Nat.add_le_add hd (ih ht)

theorem update_spec (vs : List Nat) (acct : β → Nat → Rat)
    (law : Law xs) (laws : ∀ d ∈ xs, Law (next d.item)) :
    let ys := update vs acct next xs
    Law ys ∧ ys.length ≤ vs.length + 1 ∧
      (∀ y ∈ ys, ∃ d ∈ xs, ∃ c ∈ next d.item, y.item = c.item) ∧
      ∀ us ⊆ vs, avg ys (onSet acct us) = avg xs (fun a => avg (next a) (onSet acct us)) := by
  obtain ⟨ok,sub,len,_,eq⟩ := compress_spec vs acct (branch_law law laws)
  refine ⟨ok,len,?_,fun us hu => (eq us hu).trans (branch_avg _ _ _)⟩
  intro y hy
  obtain ⟨z,hz,hit⟩ := List.mem_map.mp (sub (List.mem_map.mpr ⟨y,hy,rfl⟩))
  obtain ⟨d,hd,mem⟩ := List.mem_flatMap.mp hz
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  exact ⟨d,hd,c,hc,hit.symm⟩

end KMST.Support
