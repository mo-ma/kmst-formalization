import KMSTRAM.RestoreValid
import KMSTRAM.Lookup

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The first crossing edge is unchanged by keeping previously selected
edges in the pool. Both endpoints are already in the partial tree. -/
namespace KMST.RAM
open Metric
set_option autoImplicit false

def attach (seen : List Nat) (e : Edge) (t : Tree) := extend t (orient seen e)

def takeOne (pool : List Edge) (t : Tree) :=
  match pool.find? (crosses t.vertices) with
  | none => t
  | some e => attach t.vertices e t

def build (pool : List Edge) (t : Tree) : Nat → Tree
  | 0 => t
  | k+1 => takeOne pool (build pool t k)

theorem build_shift (pool : List Edge) (t : Tree) (k : Nat) :
    build pool t (k+1) = build pool (takeOne pool t) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (takeOne pool) ih

theorem ignore_erase (l : List Edge) {p : Edge → Bool} {e : Edge} (no : p e ≠ true) :
    (l.erase e).find? p = l.find? p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = e
    · subst a;rw [List.erase_cons_head,List.find?_cons_of_neg no]
    rw [List.erase_cons_tail (by simpa using h),List.find?_cons,List.find?_cons,ih]

theorem closed_edge {e : Edge} {t : Tree} {seen : List Nat}
    (yes : crosses t.vertices e = true) (sub : (attach t.vertices e t).vertices ⊆ seen) :
    crosses seen e ≠ true := by
  have old : t.vertices ⊆ seen := fun _ hv => sub (List.mem_cons_of_mem _ hv)
  have new : (orient t.vertices e).v ∈ seen := sub List.mem_cons_self
  by_cases h : e.u ∈ t.vertices
  · rw [orient,if_pos h] at new
    simp [crosses,old h,new]
  · have v : e.v ∈ t.vertices := by simpa [crosses,h] using yes
    rw [orient,if_neg h] at new
    have u : e.u ∈ seen := new
    simp [crosses,u,old v]

theorem unchanged (k : Nat) (pool l : List Edge) (t : Tree)
    (eq : ∀ seen, t.vertices ⊆ seen → l.find? (crosses seen) = pool.find? (crosses seen)) :
    extendTree k l t = build pool t k := by
  induction k generalizing l t with
  | zero => rfl
  | succ k ih =>
    rw [build_shift,extendTree,takeOne,← eq _ (List.Subset.refl _)]
    cases h : l.find? (crosses t.vertices) with
    | none =>
      have fix : takeOne pool t = t := by
        rw [takeOne,← eq _ (List.Subset.refl _),h]
      have all (j : Nat) : build pool t j = t := by
        induction j with
        | zero => rfl
        | succ j prev => rw [build,prev,fix]
      exact (all _).symm
    | some e =>
      refine ih (l.erase e) (attach t.vertices e t) ?_
      intro seen sub
      rw [ignore_erase _ (closed_edge (List.find?_some h) sub)]
      exact eq seen (fun _ hx => sub (List.mem_cons_of_mem _ hx))

theorem extract_eq (k r : Nat) (pool : List Edge) :
    extract k r pool = build pool ⟨[r],[]⟩ (k-1) :=
  unchanged _ _ _ _ (fun _ _ => rfl)

theorem build_length (pool : List Edge) (r k : Nat) :
    let t := build pool ⟨[r],[]⟩ k
    t.vertices.length ≤ k+1 ∧ t.edges.length ≤ k := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [build,takeOne]
    split <;> first | omega | (simp only [attach,extend,List.length_cons];omega)

end KMST.RAM
