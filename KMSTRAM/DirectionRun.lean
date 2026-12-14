import KMSTRAM.KernelRun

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

theorem member_cells {us : List α} {a : α} (e : α → Data) (h : a ∈ us) :
    cells (e a) ≤ cells (row e us) := by
  induction us with
  | nil => contradiction
  | cons b bs ih =>
    simp only [row,cells]
    rcases List.mem_cons.mp h with rfl|mem
    · omega
    · have := ih mem;omega

theorem Fast.direction {e : ι → α → Data} {ys : ι → List α}
    (list : Fast src x (fun j => row (e j) (ys j))) (s : Space src x)
    (foot : Foot src (fun j => row (e j) (ys j)))
    (num : Fast src x (fun j => .atom (fs j).length))
    (packed : Fast src x (fun j => row (col (e j)) ((ys j).map (Support.pack (fs j)))))
    (bound : Bound src m)
    (fit : ∀ j, ∃ d, 0 < d ∧ d ≤ 2^(m j) ∧ ∀ f ∈ fs j, ∀ a ∈ ys j, Bit.On d (m j) (f a))
    (large : ∀ j, (fs j).length < (ys j).length) :
    Fast src x (fun j => row (weighted (e j)) (Support.direction (fs j) (ys j))) := by
  let Z (j : ι) : Tableau := ⟨α,e j,fs j,(ys j).map (Support.pack (fs j))⟩
  let d j := Classical.choose (fit j)
  let l j := (ys j).length
  have len : Bound src l := list.dlen s
  have size : Bound src (fun j => (fs j).length) := len.mono (fun j => Nat.le_of_lt (large j))
  have cap := (bound.add len).mul size
  have run : TableRun src Z := by
    refine ⟨d,_,_,_,_,bound,cap,len,foot,?_⟩
    intro j
    obtain ⟨pos,le,all⟩ := Classical.choose_spec (fit j)
    have high : (fs j).length ≤ 2^(l j) :=
      Nat.le_trans (Nat.le_of_lt (large j)) (Nat.le_of_lt Nat.lt_two_pow_self)
    have minors := Bit.initial_minors high all
    refine ⟨pos,le,?_,?_,?_,?_,1,?_⟩
    · simp [Z,l]
    · simpa [Z] using large j
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact member_cells _ ha
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      rfl
    · simpa [Z,Support.pack,List.map_map,Function.comp_def] using minors
  have result := run.run num (packed.congr (fun j => (matrix_eq _ _).symm))
  exact result.congr (by intro j;rw [Tableau.result,vector_eq];rfl)

end KMST.RAM
