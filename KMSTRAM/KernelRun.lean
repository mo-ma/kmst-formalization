import KMSTRAM.TableauSize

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

variable {Z : ι → Tableau} {v : ι → Nat}

theorem Foot.space (h : Foot src x) : Space src x := ((Space.words src).extend h).snd

theorem Bound.ratCells (h : Bound src n) :
    Bound src (fun j => RAM.ratCells (n j)) :=
  ((Bound.const _ 12).mul h).add (.const _ 22)

theorem Bound.vecCells (h : Bound src n) (len : Bound src l) :
    Bound src (fun j => RAM.vecCells (n j) (l j)) :=
  (((h.ratCells.add (.const _ 4)).mul len).add (.const _ 2))

theorem Bound.elimBits (h : Bound src n) (num : Bound src m) (len : Bound src l) :
    Bound src (fun j => Bit.stepBits (n j) (m j) (l j)) :=
  (((h.add num).add len).add (h.add num)).add (.const _ 1)

structure TableRun (src : ι → List Nat) (Z : ι → Tableau) : Prop where
  cap : ∃ d m n l v : ι → Nat, Bound src m ∧ Bound src n ∧ Bound src l ∧ Bound src v ∧
    ∀ j, Tableau.Fit (d j) (m j) (n j) (l j) (v j) (Z j)

namespace TableRun
variable (h : TableRun src Z)
include h

theorem pull (ix : κ → ι) : TableRun (fun m => src (ix m)) (fun m => Z (ix m)) := by
  obtain ⟨d,m,n,l,v,a,b,c,e,ok⟩ := h.cap
  exact ⟨fun j => d (ix j),fun j => m (ix j),fun j => n (ix j),fun j => l (ix j),
    fun j => v (ix j),a.pull ix,b.pull ix,c.pull ix,e.pull ix,fun j => ok (ix j)⟩

theorem count : Bound src (fun j => (Z j).fs.length) := by
  obtain ⟨_,_,_,_,_,_,_,cap,_,ok⟩ := h.cap
  exact cap.mono (fun j => Nat.le_trans (Nat.le_of_lt (ok j).large) (ok j).length)

theorem depth (le : ∀ j, n j ≤ (Z j).fs.length) :
    TableRun src (fun j => (Z j).atDepth (n j)) := by
  obtain ⟨_,_,_,_,_,a,b,c,e,ok⟩ := h.cap
  have v := e.add ((((b.add a).vecCells c).add (.const _ 2)).mul (h.count.mono le))
  exact ⟨_,_,_,_,_,a,b,c,v,fun j => (ok j).atDepth (le j)⟩

theorem room : Foot src (fun j => matData (Z j).input) := by
  obtain ⟨_,_,_,_,_,a,b,c,e,ok⟩ := h.cap
  have cap := e.add (((b.add a).vecCells c).add (.const _ 2))
  exact (((cap.add (.const _ 4)).mul c).add (.const _ 2)).mono (fun j => (ok j).input)

theorem output : Foot src (fun j => vecData (Z j).result) := by
  obtain ⟨_,_,_,_,_,a,b,c,e,ok⟩ := h.cap
  have cap := (e.add (((b.elimBits a c).mul c).ratCells)).add (.const _ 2)
  exact (((cap.add (.const _ 4)).mul c).add (.const _ 2)).mono (fun j => (ok j).output)

theorem forward : Fast src (fun j => matData (Z j).input) (fun j => matData (Z j).descend.input) :=
  ((Fast.id _ _).eliminate h.room.space).congr (fun j => (Z j).step.symm)

theorem backward (pos : ∀ j, 0 < (Z j).fs.length) (tail : Foot src (fun j => vecData (Z j).descend.result)) :
    Fast src (fun j => .pair (matData (Z j).input) (vecData (Z j).descend.result))
      (fun j => vecData (Z j).result) := by
  have arg := Fast.id src (fun j => .pair (matData (Z j).input) (vecData (Z j).descend.result))
  have lower := arg.snd.congr (z := fun j => row (weighted (col id)) (Z j).lower)
    (fun j => (Z j).lower_eq)
  exact (arg.fst.restoreCoeffs lower (h.room.pair tail).space).congr (fun j => ((Z j).back (pos j)).symm)

theorem run (num : Fast src x (fun j => .atom (Z j).fs.length))
    (start : Fast src x (fun j => matData (Z j).input)) :
    Fast src x (fun j => vecData (Z j).result) := by
  let cnt j := (Z j).fs.length
  let ix (m : Steps cnt) := m.1
  have le (m : Steps cnt) : m.2.val < (Z m.1).fs.length := m.2.isLt
  have sub := h.pull ix
  have prev := sub.depth (n := fun m : Steps cnt => m.2.val) (fun m => Nat.le_of_lt (le m))
  have tail := sub.depth (n := fun m : Steps cnt => m.2.val+1) (fun m => le m)
  have last := h.depth (n := cnt) (fun _ => Nat.le_refl _)
  refine num.recurse h.count (fun j k => matData ((Z j).atDepth k).input)
    (fun j k => vecData ((Z j).atDepth k).result) start prev.forward ?_
    (prev.backward (fun m => by dsimp only [ix];rw [Tableau.depth];exact Nat.sub_pos_of_lt (le m)) tail.output)
  refine ((Fast.id _ _).kernelZero last.room.space).congr ?_
  intro j
  dsimp only [cnt]
  rw [Tableau.base _ (by rw [Tableau.depth,Nat.sub_self])]
  rfl

end TableRun
end KMST.RAM
