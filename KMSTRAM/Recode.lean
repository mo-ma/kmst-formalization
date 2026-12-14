import KMSTRAM.Eliminate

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

def recode (enc : α → Data) (c : Column α) : Column Data := ⟨enc c.src,c.vec⟩
def matrix (enc : α → Data) (cs : List (Column α)) := cs.map (recode enc)
def vector (enc : α → β) (xs : List (Weight α)) := xs.map (Weight.map enc)
def matData := row (col (id : Data → Data))
def vecData := row (weighted (id : Data → Data))

theorem matrix_eq (enc : α → Data) (cs : List (Column α)) :
    matData (matrix enc cs) = row (col enc) cs := by
  unfold matData matrix
  rw [row_map]
  rfl

theorem vector_eq (enc : α → Data) (xs : List (Weight α)) :
    vecData (vector enc xs) = row (weighted enc) xs := by
  unfold vecData vector
  rw [row_map]
  rfl

theorem pivot_matrix (enc : α → Data) (cs : List (Column α)) :
    pivot (matrix enc cs) = (pivot cs).map (fun z => (recode enc z.1,matrix enc z.2)) := by
  unfold matrix
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,pivot,pivot,ih,show Support.head (recode enc c) = Support.head c from rfl]
    split
    · cases pivot cs <;> rfl
    · rfl

theorem eliminate_matrix (enc : α → Data) (cs : List (Column α)) :
    matData (matrix (col enc) (eliminate cs)) =
      row (col (col id)) (eliminate (matrix enc cs)) := by
  rw [matrix_eq]
  unfold eliminate
  rw [pivot_matrix]
  cases pivot cs with
  | none =>
    change row _ (cs.map Support.drop) = row _ ((cs.map (recode enc)).map Support.drop)
    rw [row_map,row_map,row_map];rfl
  | some v =>
    obtain ⟨p,ys⟩ := v
    change row _ (ys.map (Support.reduce p)) =
      row _ ((ys.map (recode enc)).map (Support.reduce (recode enc p)))
    rw [row_map,row_map,row_map];rfl

theorem restore_matrix (enc : α → Data) (cs : List (Column α)) (ds : List (Weight (Column α))) :
    vecData (vector enc (restoreCoeffs cs ds)) =
      vecData (restoreCoeffs (matrix enc cs) (vector (recode enc) ds)) := by
  have same : vector enc (ds.map (Weight.map Column.src)) =
      (vector (recode enc) ds).map (Weight.map Column.src) := by
    simp only [vector,List.map_map];rfl
  have amt : avg (vector (recode enc) ds) Support.head = avg ds Support.head := by
    rw [vector,avg_map];rfl
  unfold restoreCoeffs
  rw [pivot_matrix]
  cases pivot cs with
  | none => exact congrArg vecData same
  | some v =>
    obtain ⟨p,ys⟩ := v
    dsimp only [Option.map]
    rw [amt]
    exact congrArg vecData (congrArg (List.cons (⟨enc p.src,
      -(avg ds Support.head / Support.head p)⟩ : Weight Data)) same)

theorem recover_matrix (enc : α → Data) (ds : List (Weight (Column α))) :
    row (weighted (col id)) (vector (recode enc) ds) = row (weighted (col enc)) ds := by
  rw [vector,row_map]
  rfl

theorem start_matrix (enc : α → Data) (cs : List (Column α)) :
    vector enc (kernel 0 cs) = kernel 0 (matrix enc cs) := by
  cases cs with
  | nil => rfl
  | cons c cs => simp only [vector,kernel,matrix,List.map_cons,List.map_map];rfl

theorem Fast.kernelZero (list : Fast src x (fun j => row (col enc) (cs j))) (s : Space src x) :
    Fast src x (fun j => row (weighted enc) (kernel 0 (cs j))) := by
  let fn (k : Nat) (c : Column α) : Weight α := ⟨c.src,if k = 0 then 1 else 0⟩
  have arg := Fast.id (fun m : Slots cs => src m.1) (indexed x (col enc) cs)
  have flag := (Decides.eq arg.snd (Fast.const _ _ 0)).select fraction (a := fun _ => 1)
    (b := fun _ => 0) (Fast.fixed _ _ _) (Fast.fixed _ _ _)
  have vals := list.mapIdx (list.len s) (weighted enc) (fun _ => fn) (arg.fst.snd.fst.pair flag)
  refine vals.congr ?_
  intro j
  cases cs j with
  | nil => rfl
  | cons c cs =>
    simp only [List.mapIdx_cons,kernel,fn,if_true,Nat.add_one_ne_zero,if_false]
    apply congrArg (row (weighted enc))
    apply congrArg (List.cons _)
    refine List.ext_getElem (by simp) ?_
    intro k _ _
    simp

end KMST.RAM
