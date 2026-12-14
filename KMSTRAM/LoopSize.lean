import KMSTRAM.Shifting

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

variable {e : ι → α → Data} {moves : ι → List (Move α)} {vs : ι → List Nat}
  {acct : ι → α → Nat → Rat}

theorem Fast.diterate {δ : Type} (count : Fast src x (fun i => .atom (n i)))
    (cap : Bound src n) (e : ι → δ → Data) (states : ι → Nat → δ)
    (init : Fast src x (fun j => e j (states j 0)))
    (step : Fast (fun m : Steps n => src m.1)
      (fun m => .pair (x m.1) (e m.1 (states m.1 m.2.val)))
      (fun m => e m.1 (states m.1 (m.2.val+1)))) :
    Fast src x (fun j => e j (states j (n j))) :=
  (count.loop cap (fun j k => (x j).pair (e j (states j k))) ((Fast.id _ _).pair init)
    ((Fast.id _ _).fst.pair step)).snd

theorem loop_short {fs : List (α → Rat)} {xs : List (Weight α)} (safe : Safe xs) (k : Nat) :
    Preserves fs xs (Support.loop fs k xs).1 ∧ (Support.loop fs k xs).1.length ≤ xs.length := by
  induction k generalizing xs with
  | zero => exact ⟨⟨List.Subset.refl _,safe,fun _ _ => rfl⟩,Nat.le_refl _⟩
  | succ k ih =>
    rw [Support.loop]
    split
    · rename_i large
      obtain ⟨s,len⟩ := step_spec safe large
      obtain ⟨q,l⟩ := ih s.safe
      exact ⟨⟨List.Subset.trans q.sub s.sub,q.safe,fun f hf => (q.agree f hf).trans (s.agree f hf)⟩,
        Nat.le_trans l (Nat.le_of_lt len)⟩
    · exact ⟨⟨List.Subset.refl _,safe,fun _ _ => rfl⟩,Nat.le_refl _⟩

theorem loop_more (fs : List (α → Rat)) (k : Nat) (xs : List (Weight α)) :
    (Support.loop fs (k+1) xs).1 =
      let prev := (Support.loop fs k xs).1
      if fs.length < prev.length then Support.step fs prev else prev := by
  induction k generalizing xs with
  | zero => simp only [Support.loop];split <;> rfl
  | succ k ih =>
    rw [Support.loop]
    split
    · rename_i large
      conv => rhs;rw [Support.loop,if_pos large]
      exact ih _
    · rename_i small
      conv => rhs;rw [Support.loop,if_neg small]
      exact (if_neg small).symm

theorem Bound.slideSize (h : Bound src n) (len : Bound src l) (count : Bound src k) :
    Bound src (fun j => Bit.slideBits (n j) (l j) (k j)) :=
  let dir := ((((h.add len).mul count).elimBits h len).mul count)
  (dir.add dir).add (.const _ 1)

theorem tagged_limits (data : Fast src x (fun j => row (weighted (tagged (e j) (fs j))) (xs j)))
    (s : Space src x) :
    ∃ m n, Bound src m ∧ Bound src n ∧
      ∀ j, Bit.Masses (m j) (xs j) ∧ Bit.CoordinatesFit (n j) (fs j) (xs j) := by
  let qs j := (xs j).map Weight.mass
  let coords j := (xs j).flatMap fun w => (fs j).map (fun f => f w.item)
  have all : Fast src x (fun j => row fraction (qs j)) :=
    data.dmap (data.dlen s) (fun _ => fraction) (fun _ => Weight.mass) (by exact (Fast.id _ _).snd.snd)
  have vals : Fast src x (fun j => row fraction (coords j)) :=
    data.dflatMap s (fun _ => fraction) (fun j w => (fs j).map (fun f => f w.item))
      (by exact (Fast.id _ _).snd.fst.snd)
  refine ⟨_,_,(all.digits s).bound,(vals.digits s).bound,?_⟩
  intro j
  obtain ⟨pos,le,h⟩ := Param.common_size (qs j)
  obtain ⟨pos',le',v⟩ := Param.common_size (coords j)
  refine ⟨⟨_,pos,le,fun w hw => h _ (List.mem_map_of_mem hw)⟩,_,pos',le',?_⟩
  intro f hf a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact v _ (List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,hf,rfl⟩⟩)

end KMST.RAM
