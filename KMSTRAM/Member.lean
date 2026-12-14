import KMSTRAM.Proposal

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

variable {ι α : Type} {src : ι → List Nat} {x : ι → Data}
  {xs : ι → List α} {a : ι → α} {e : α → Data}

theorem Fast.memberSpace (l : Fast src x (fun i => row e (xs i))) (s : Space src x)
    (mem : ∀ i, a i ∈ xs i) : Space src (fun i => .pair (x i) (e (a i))) := by
  have existsIx (i : ι) : ∃ j : Fin (xs i).length, (xs i)[j.val] = a i := by
    obtain ⟨k,hk,eq⟩ := List.getElem_of_mem (mem i)
    exact ⟨⟨k,hk⟩,eq⟩
  let ix (i : ι) : Slots xs := ⟨i,Classical.choose (existsIx i)⟩
  have eq : (fun i => item xs (ix i)) = a :=
    funext (fun i => Classical.choose_spec (existsIx i))
  have bound : Space src (fun i => .pair (x i) (e (item xs (ix i)))) := (l.slots s).pull ix
  exact ((Fast.id _ _).congr (z := fun i => .pair (x i) (e (a i)))
    (fun i => congrArg (fun b => Data.pair (x i) (e b)) (congrFun eq i))).space bound

end KMST.RAM
