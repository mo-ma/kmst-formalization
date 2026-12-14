import KMSTRAM.Recode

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

theorem wide_cells {n m : Nat} (h : m ≤ 2^n) : cells (wide m) ≤ 4*(n+1)+2 := by
  have r : ∀ a ∈ binary m, cells (Data.atom a) ≤ 0 := fun _ _ => Nat.le_refl _
  exact Nat.le_trans (row_size r) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (small_width h)) _)

def ratCells (n : Nat) := 12*n+22

theorem rational_cells {n : Nat} {q : Rat} (h : Bit.Small n q) :
    cells (fraction q) ≤ ratCells n := by
  have l := wide_cells (n := n) (m := q.num.toNat) (Nat.le_trans (by omega) h.1)
  have r := wide_cells (n := n) (m := (-q.num).toNat) (Nat.le_trans (by omega) h.1)
  have b := wide_cells h.2
  simp only [fraction,signed,cells,ratCells]
  omega

def vecCells (n l : Nat) := (ratCells n+4)*l+2

theorem rational_row {n l : Nat} {vs : List Rat}
    (h : ∀ q ∈ vs, Bit.Small n q) (len : vs.length ≤ l) :
    cells (row fraction vs) ≤ vecCells n l :=
  Nat.le_trans (row_size (fun q hq => rational_cells (h q hq)))
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _)

def reducedForms (fs : List (α → Rat)) (cs : List (Column α)) : List (Column α → Rat) :=
  match fs with
  | [] => []
  | f::gs =>
    match pivot cs with
    | none => gs.map (fun g x => g (Column.src x))
    | some (p,_) => gs.map (adjusted f p)

theorem reduced_length (fs : List (α → Rat)) (cs : List (Column α)) :
    (reducedForms fs cs).length = fs.length - 1 := by
  cases fs with
  | nil => rfl
  | cons f gs =>
    unfold reducedForms
    cases pivot cs <;> simp

structure Tableau where
  A : Type
  enc : A → Data
  fs : List (A → Rat)
  cs : List (Column A)

namespace Tableau

def descend (z : Tableau) : Tableau :=
  ⟨Column z.A,col z.enc,reducedForms z.fs z.cs,eliminate z.cs⟩

def atDepth (z : Tableau) : Nat → Tableau
  | 0 => z
  | k+1 => (atDepth z k).descend

def input (z : Tableau) := matrix z.enc z.cs
def result (z : Tableau) := vector z.enc (kernel z.fs.length z.cs)
def lower (z : Tableau) := vector (recode z.enc) (kernel z.fs.length.pred (eliminate z.cs))

theorem depth (z : Tableau) (k : Nat) : (z.atDepth k).fs.length = z.fs.length - k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [atDepth,descend,reduced_length,ih];omega

theorem step (z : Tableau) : matData z.descend.input =
    row (col (col id)) (eliminate z.input) := eliminate_matrix z.enc z.cs

theorem lower_eq (z : Tableau) : vecData z.descend.result = row (weighted (col id)) z.lower := by
  simp only [descend,result,lower,reduced_length,Nat.pred_eq_sub_one]
  rw [vector_eq,recover_matrix]

theorem back (z : Tableau) (pos : 0 < z.fs.length) :
    vecData z.result = vecData (restoreCoeffs z.input z.lower) := by
  unfold result input lower
  conv => lhs;rw [← Nat.succ_pred_eq_of_pos pos,kernel_succ]
  exact restore_matrix _ _ _

theorem base (z : Tableau) (eq : z.fs.length = 0) : z.result = kernel 0 z.input := by
  rw [result,eq,start_matrix];rfl

structure Fit (d m n l v : Nat) (z : Tableau) : Prop where
  pos : 0 < d
  cap : d ≤ 2^m
  length : z.cs.length ≤ l
  large : z.fs.length < z.cs.length
  sources : ∀ x ∈ z.cs, cells (z.enc x.src) ≤ v
  ready : Support.Ready z.fs z.cs
  minors : ∃ b, Bit.Minors d b n z.fs (z.cs.map Column.src)

variable {d m n l v : Nat} {z : Tableau}

theorem Fit.column (h : Fit d m n l v z) (c : Column z.A) (hc : c ∈ z.cs) :
    cells (col z.enc c) ≤ v + (vecCells (n+m) l + 2) := by
  have size : cells (row fraction c.vec) ≤ vecCells (n+m) l := by
    rw [h.ready c hc]
    refine rational_row ?_ (by rw [List.length_map];exact Nat.le_trans (Nat.le_of_lt h.large) h.length)
    intro q hq
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
    obtain ⟨b,a⟩ := h.minors
    have on := (a.entry hf (List.mem_map_of_mem hc)).mono (Nat.le_add_right n m)
    exact on.small (Nat.mul_pos a.pos h.pos) (by rw [Nat.pow_add];exact Nat.mul_le_mul a.bound h.cap)
  have cap := h.sources c hc
  rw [col,cells]
  omega

end Tableau
end KMST.RAM
