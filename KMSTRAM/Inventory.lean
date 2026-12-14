import KMSTRAM.Network

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {u : ι → Input} {B z q : ι → Rat} {b : ι → Bool} {r : ι → Search.Result}
  {a : ι → Tree} {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel}

open Second Purchase

variable {G : ι → Graph} {T : ι → Table} {es : ι → List Edge} {e : ι → Edge}
  {v : ι → Nat} {l : ι → List Part} {d f : ι → Part}

def merged (U : Table) (e : Edge) := Purchase.join e (U e.u) (U e.v)

def updatePart (h : Rat) (U : Table) (e : Edge) :=
  if h ≤ e.weight then U
  else if h ≤ (merged U e).cost then store U e.u (unitPart e.u)
  else store U e.u (merged U e)

def releasePart (h : Rat) (U : Table) (e : Edge) : List Part :=
  if h ≤ e.weight then [U e.v]
  else if h ≤ (merged U e).cost then [merged U e]
  else []

theorem group_step (h : Rat) (r : Nat) (f : Edge) (es : List Edge) (T : Table) :
    group h r (f::es) T = releasePart h T f ++ group h r es (updatePart h T f) := by
  simp only [group,releasePart,updatePart,merged]
  split
  · rfl
  · split <;> rfl

theorem group_count (h : Rat) (r : Nat) (es : List Edge) (T : Table) :
    (group h r es T).length ≤ es.length+1 := by
  induction es generalizing T with
  | nil => exact Nat.le_refl _
  | cons f es ih =>
    rw [group_step,List.length_append,List.length_cons]
    have top : (releasePart h T f).length ≤ 1 := by
      unfold releasePart
      split
      · exact Nat.le_refl _
      · split <;> simp
    have := ih (updatePart h T f)
    omega

def stock (U : Table) (xs : List Nat) :=
  (xs.map fun v => (U v).edges.length).sum

theorem stock_store {xs : List Nat} {u : Nat} (nd : xs.Nodup) (mem : u ∈ xs) (U : Table) (p : Part) :
    stock (store U u p) xs + (U u).edges.length = stock U xs + p.edges.length := by
  induction xs with
  | nil => contradiction
  | cons v xs ih =>
    have ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp only [stock,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp mem with rfl|mem
    · have same : xs.map (fun w => (store U u p w).edges.length) =
          xs.map (fun w => (U w).edges.length) := by
        apply List.map_congr_left
        intro w hw
        have ne : w ≠ u := fun eq => fresh (eq ▸ hw)
        simp [store,ne]
      rw [same]
      simp [store]
      omega
    · have ne : v ≠ u := fun eq => fresh (eq ▸ mem)
      have := ih tail mem
      rw [store,if_neg ne]
      omega

theorem stock_le {xs : List Nat} {u : Nat} (mem : u ∈ xs) (U : Table) :
    (U u).edges.length ≤ stock U xs := by
  induction xs with
  | nil => contradiction
  | cons v xs ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · simp [stock]
    · simpa [stock] using Nat.le_trans (ih mem) (Nat.le_add_left (stock U xs) (U v).edges.length)

theorem stock_unit (xs : List Nat) : stock unitPart xs = 0 := by
  induction xs with
  | nil => rfl
  | cons => simp_all [stock,unitPart]

end KMST.RAM
