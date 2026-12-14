import KMSTRAM.FirstSearch

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}

open Driver Metric

theorem tuples_valid {d m : Nat} {vs : List Nat} (mem : vs ∈ tuples m d) :
    ∀ v ∈ vs, v < m := by
  induction d generalizing vs with
  | zero => simp [tuples] at mem; simp [mem]
  | succ d ih =>
    rcases List.mem_append.mp mem with old|new
    · exact ih old
    obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp new
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp rest
    exact List.forall_mem_cons.mpr ⟨List.mem_range.mp ha,ih hy⟩

theorem keys_valid {d m N : Nat} {b : Rat} {vs : List Nat} (mem : (b,vs) ∈ keys m N d) :
    0 ≤ b ∧ ∀ v ∈ vs, v < m := by
  obtain ⟨q,grid,inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨as,ha,pair⟩ := List.mem_map.mp inside
  cases pair
  refine ⟨?_,tuples_valid ha⟩
  obtain ⟨j,_,eq⟩ := List.mem_map.mp grid
  rw [← eq]
  have base : 0 ≤ 1 + explicit.eta := by have := parameters_valid.etaLo;grind
  have inv (x : Rat) (ok : 0 ≤ x) : 0 ≤ 1/x := by
    rw [Rat.div_def,Rat.one_mul]
    by_cases eq : x = 0
    · rw [eq,Rat.inv_zero];exact Rat.le_refl
    exact Rat.le_of_lt (Rat.inv_pos.mpr (by grind))
  exact Rat.mul_nonneg (inv _ (Rat.pow_nonneg base)) (Rat.pow_nonneg base)

namespace Instance

theorem info (j : Job) : 0 ≤ (key j).1 ∧ ∀ v ∈ (key j).2, v < j.1.G.n :=
  keys_valid (d := Driver.limit) (N := bits j.1.input) (item_mem keyList j)

theorem includes (j : Job) : (key j).2 ⊆ region j := by
  intro v hv
  have good := (info j).2 _ hv
  have zero := (distances j.1.G j.1.conn).self v
  simp only [distances,good,and_self,if_true] at zero
  have eta : 0 ≤ explicit.eta := Rat.le_of_lt parameters_valid.etaLo
  refine retained_iff.mpr ⟨good,v,hv,?_⟩
  rw [zero]
  exact Rat.mul_nonneg eta (Rat.mul_nonneg eta (info j).1)

theorem fixed_valid (j : Valid) : (base j).fixed ⊆ (base j).vertices := by
  apply List.cons_subset.mpr
  refine ⟨List.mem_range.mpr (base j).validRoot,?_⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (show u ∈ (key j.val).2.tail.map
    (code (region j.val)) from hu)
  exact List.mem_range.mpr (List.idxOf_lt_length_of_mem (includes j.val (List.mem_of_mem_tail hv)))

theorem prepared : Problem raw env base := ⟨problem_fast,start_graph.vertices,storage⟩

theorem quota_run : Counter raw env goal := ⟨goal_fast,goal_bound⟩

theorem first_search : Fast raw env (fun j => outcome (First.search (base j) (price j) (goal j))) :=
  prepared.search fixed_valid price_fast quota_run

end Instance
end KMST.RAM
