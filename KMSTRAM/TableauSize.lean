import KMSTRAM.Tableau

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.RAM
open Growth Support Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {α β : Type} {enc : α → Data} {cs : ι → List (Column α)}
  {a b : ι → Column α} {ds : ι → List (Weight (Column α))}
  {xs : ι → List (Weight α)} {fs : ι → List (α → Rat)} {m l : ι → Nat}

namespace Tableau
variable {d m n l v : Nat} {z : Tableau}

theorem Fit.next (h : Fit d m n l v z) (pos : 0 < z.fs.length) :
    Fit d m n l (v + (vecCells (n+m) l + 2)) z.descend := by
  have cell := h.column
  obtain ⟨A,enc,fs,cs⟩ := z
  obtain ⟨pd,le,len,large,_,r,b,a⟩ := h
  cases fs with
  | nil => contradiction
  | cons f fs =>
    dsimp only at cell len large r a
    rw [List.length_cons] at large
    cases hit : pivot cs with
    | none =>
      simp only [descend,eliminate,reducedForms,hit]
      refine ⟨pd,le,by simpa using len,by simp only [List.length_map];omega,?_,r.drop,_,Bit.drop_minors a⟩
      intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      exact cell c hc
    | some pair =>
      obtain ⟨p,ys⟩ := pair
      obtain ⟨ne,perm⟩ := pivot_spec hit
      have ok : Support.Ready (f::fs) (p::ys) := fun x hx => r _ (perm.mem_iff.mp hx)
      have sub : Bit.Minors d b n (f::fs) ((p::ys).map Column.src) :=
        a.sub (List.Subset.refl _) (fun _ hx => (perm.map Column.src).mem_iff.mp hx) (Nat.le_refl _)
      have pe := perm.length_eq
      rw [List.length_cons] at pe
      simp only [descend,eliminate,reducedForms,hit]
      refine ⟨pd,le,by simp only [List.length_map];omega,by simp only [List.length_map];omega,
        ?_,ok.reduce,Bit.reduce_minors ok sub pd ne⟩
      intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      exact cell c (perm.mem_iff.mp (List.mem_cons_of_mem _ hc))

theorem Fit.atDepth (h : Fit d m n l v z) {k : Nat} (le : k ≤ z.fs.length) :
    Fit d m n l (v + (vecCells (n+m) l + 2)*k) (z.atDepth k) := by
  induction k with
  | zero => simpa [Tableau.atDepth]
  | succ k ih =>
    rw [Tableau.atDepth,Nat.mul_succ,← Nat.add_assoc]
    exact (ih (Nat.le_of_succ_le le)).next (by rw [depth];omega)

def tableCost (m n l v : Nat) := (v + (vecCells (n+m) l + 2) + 4) * l + 2
def weightCost (m n l v : Nat) := (v + ratCells (Bit.stepBits n m l * l) + 2 + 4) * l + 2

theorem Fit.input (h : Fit d m n l v z) : cells (matData z.input) ≤ tableCost m n l v := by
  rw [Tableau.input,matrix_eq]
  exact Nat.le_trans (row_size h.column) (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.length) _)

theorem Fit.output (h : Fit d m n l v z) : cells (vecData z.result) ≤ weightCost m n l v := by
  rw [result,vector_eq]
  obtain ⟨b,minor⟩ := h.minors
  have cap : z.cs.length ≤ 2^l := Nat.le_trans h.length (Nat.le_of_lt Nat.lt_two_pow_self)
  have fit := Bit.kernel_bits h.ready h.large cap h.pos h.cap minor
  have k := Nat.le_trans (Nat.le_of_lt h.large) h.length
  obtain ⟨b,hb,sz,all⟩ := fit.mono (Nat.mul_le_mul_left _ k)
  have dep := (Support.kernel_spec h.ready h.large).perm
  have eq := dep.length_eq
  rw [List.length_map,List.length_map] at eq
  have size : (kernel z.fs.length z.cs).length ≤ l := Nat.le_trans (Nat.le_of_eq eq) h.length
  refine Nat.le_trans (row_size (k := v + ratCells (Bit.stepBits n m l * l) + 2) ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _)
  intro w hw
  obtain ⟨c,hc,he⟩ := List.mem_map.mp (dep.mem_iff.mp (List.mem_map_of_mem hw))
  have val := rational_cells ((all w hw).small hb sz)
  rw [weighted,cells,← he]
  exact Nat.add_le_add_right (Nat.add_le_add (h.sources c hc) val) _

end Tableau
end KMST.RAM
