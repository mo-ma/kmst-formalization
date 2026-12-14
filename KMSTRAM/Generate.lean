import KMSTRAM.PassRun

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {α β : Type} {e : ι → α → Data} {xs : ι → List α} {ys : ι → List β}

theorem Fast.generate (num : Counter src x (fun j => (xs j).length))
    (atIndex : Fast (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (.atom m.2.val))
      (fun m => e m.1 (item xs m))) :
    Fast src x (fun j => row (e j) (xs j)) := by
  let vs j := List.range (xs j).length
  let ix (m : Slots vs) : Slots xs := ⟨m.1,⟨m.2.val,by simpa [vs] using m.2.isLt⟩⟩
  let fn (j : ι) (k : Nat) := if h : k < (xs j).length then e j ((xs j)[k]) else Data.atom 0
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have eq (m : Slots vs) : item vs m = m.2.val := List.getElem_range _
  have run := (arg.congr (z := fun m => .pair (x m.1) (.atom (ix m).2.val))
    (by intro m;rw [eq])).comp (atIndex.pull ix)
  have list := num.run.range num.bound
  have out := list.map (num.bound.mono (by simp)) _root_.id fn
    (run.congr (by intro m;have ok : m.2.val < (xs m.1).length := (ix m).2.isLt;rw [eq];simp only [fn,dif_pos ok];rfl))
  refine out.congr ?_
  intro j
  have same : (vs j).map (fn j) = (xs j).map (e j) := by
    refine List.ext_getElem (by simp [vs]) ?_
    intro k hk hl
    have ok : k < (xs j).length := by simpa using hl
    simp [vs,fn,ok]
  change row _root_.id ((vs j).map (fn j)) = _
  rw [same,row_map]
  rfl

theorem Fast.dnth (h : Fast src x (fun j => row (e j) (xs j))) (s : Space src x)
    (index : Fast src x (fun j => .atom (k j))) (lt : ∀ j, k j < (xs j).length) :
    Fast src x (fun j => e j ((xs j)[k j]'(lt j))) := by
  have result := h.asData.nth index (h.asData.len s) (by simpa using lt)
  exact result.congr (by simp)

theorem Fast.restList {enc : α → Data} (h : Fast src x (fun j => row enc (xs j))) (s : Space src x) :
    Fast src x (fun j => row enc (xs j).tail) := by
  have k := (Counter.mk h.length (h.len s)).min (Counter.const _ _ 1)
  have done := h.drop k.run k.bound (fun _ => Nat.min_le_left _ _)
  exact done.congr (by intro j;cases xs j <;> simp [Nat.min_eq_right])

theorem Fast.zipWith {γ : Type} {d : ι → β → Data} (left : Fast src x (fun j => row (e j) (xs j)))
    (right : Fast src x (fun j => row (d j) (ys j))) (s : Space src x)
    (out : ι → γ → Data) (fn : ι → α → β → γ)
    (computePair : ∀ {κ : Type} (ix : κ → ι) {env : κ → Data} {a : κ → α} {b : κ → β},
      Fast (fun m => src (ix m)) env (fun m => x (ix m)) →
      Space (fun m => src (ix m)) env →
      Fast (fun m => src (ix m)) env (fun m => e (ix m) (a m)) →
      Fast (fun m => src (ix m)) env (fun m => d (ix m) (b m)) →
      (∀ m, a m ∈ xs (ix m)) → (∀ m, b m ∈ ys (ix m)) →
      Fast (fun m => src (ix m)) env (fun m => out (ix m) (fn (ix m) (a m) (b m)))) :
    Fast src x (fun j => row (out j) (List.zipWith (fn j) (xs j) (ys j))) := by
  let zs j := List.zipWith (fn j) (xs j) (ys j)
  let ix (m : Slots zs) := m.1
  have num := (Counter.mk left.dlength (left.dlen s)).min (Counter.mk right.dlength (right.dlen s))
  refine Fast.generate (num.congr (by simp)) ?_
  have arg := Fast.id (fun m : Slots zs => src m.1) (fun m => .pair (x m.1) (.atom m.2.val))
  have room := (s.pull ix).extend (Foot.atom _ (fun m => m.2.val))
  have ok (m : Slots zs) : m.2.val < (xs m.1).length ∧ m.2.val < (ys m.1).length :=
    Nat.lt_min.mp (by simpa only [zs,List.length_zipWith] using m.2.isLt)
  have l := (arg.fst.comp (left.pull ix)).dnth room arg.snd (fun m => (ok m).1)
  have r := (arg.fst.comp (right.pull ix)).dnth room arg.snd (fun m => (ok m).2)
  have ans := computePair ix arg.fst room l r (fun m => List.getElem_mem _) (fun m => List.getElem_mem _)
  exact ans.congr (by intro m;rw [item,List.getElem_zipWith])

end KMST.RAM
