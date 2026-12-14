import KMSTRAM.LoopSize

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

theorem compress_memory (size : Bound src (fun j => (xs j).length))
    (foot : Foot src (fun j => row (weighted (tagged (e j) (fs j))) (xs j)))
    (num : Bound src (fun j => (fs j).length)) (b : Bound src m) (c : Bound src n)
    (fit : ∀ j, Bit.Masses (m j) (xs j) ∧ Bit.CoordinatesFit (n j) (fs j) (xs j))
    (safe : ∀ j, Safe (xs j)) (count : Bound src k) :
    Foot src (fun j => row (weighted (tagged (e j) (fs j))) (Support.loop (fs j) (k j) (xs j)).1) := by
  let ys j := (Support.loop (fs j) (k j) (xs j)).1
  have cap := b.add ((c.slideSize size num).mul count)
  have spec j := loop_short (fs := fs j) (safe j) (k j)
  have len : Bound src (fun j => (ys j).length) := size.mono (fun j => (spec j).2)
  let ix (u : Slots ys) := u.1
  refine Foot.dlist len (Foot.pair ((foot.pull ix).mono ?_) (Foot.price (Precision.of_small (cap.pull ix) ?_)))
  · intro u
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp ((spec u.1).1.sub (List.mem_map_of_mem (item_mem ys u)))
    have le := member_cells (weighted (tagged (e u.1) (fs u.1))) hw
    simp only [weighted,cells,eq] at le
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) le
  · intro u
    obtain ⟨d,pos,bd,all⟩ := Bit.loop_bits (fit u.1).1 (fit u.1).2 (safe u.1)
      (Nat.le_of_lt Nat.lt_two_pow_self) (k u.1)
    exact (all _ (item_mem ys u)).small pos bd

theorem Fast.compressLoop
    (list : Fast src x (fun j => row (weighted (tagged (e j) (fs j))) (xs j))) (s : Space src x)
    (foot : Foot src (fun j => row (weighted (tagged (e j) (fs j))) (xs j)))
    (num : Counter src x (fun j => (fs j).length)) (safe : ∀ j, Safe (xs j)) :
    Fast src x (fun j => row (weighted (tagged (e j) (fs j)))
      (Support.loop (fs j) (xs j).length (xs j)).1) := by
  let len j := (xs j).length
  let ix (u : Steps len) := u.1
  let ys j k := (Support.loop (fs j) k (xs j)).1
  let val (u : Steps len) := ys u.1 u.2.val
  let code j := row (weighted (tagged (e j) (fs j)))
  let env (u : Steps len) := Data.pair (x u.1) (code u.1 (val u))
  obtain ⟨m,n,b,c,fit⟩ := tagged_limits list s
  have size := list.dlen s
  have mem : Foot (fun u : Steps len => src u.1) (fun u => code u.1 (val u)) :=
    compress_memory (xs := fun u : Steps len => xs u.1) (fs := fun u => fs u.1)
      (e := fun u => e u.1) (k := fun u => u.2.val) (size.pull ix) (foot.pull ix)
      (num.bound.pull ix) (b.pull ix) (c.pull ix) (fun u => fit u.1) (fun u => safe u.1)
      ((size.pull ix).mono (fun u => Nat.le_of_lt u.2.isLt))
  have arg := Fast.id (fun u : Steps len => src u.1) env
  have count := arg.fst.comp (num.run.pull ix)
  have test := Decides.lt count arg.snd.dlength
  refine list.dlength.diterate size code ys list ?_
  refine test.casesOn ?_ ?_
  · let P := {u : Steps len // (fs u.1).length < (val u).length}
    let pj (u : P) := u.val
    have step := (arg.snd.pull pj).compressStep (((s.pull ix).extend mem).pull pj)
      (mem.pull pj) (count.pull pj) ((c.pull ix).pull pj)
      (fun u => (fit u.val.1).2.sub (loop_short (safe u.val.1) u.val.2.val).1.sub) (fun u => u.property)
    refine step.congr ?_
    intro u
    change code u.val.1 (Support.step (fs u.val.1) (val u.val)) = code u.val.1 (Support.loop _ _ _).1
    rw [loop_more]
    exact congrArg (code u.val.1) (if_pos u.property).symm
  · let P := {u : Steps len // ¬ (fs u.1).length < (val u).length}
    refine (arg.snd.pull (fun u : P => u.val)).congr ?_
    intro u
    change code u.val.1 (val u.val) = code u.val.1 (Support.loop _ _ _).1
    rw [loop_more]
    exact congrArg (code u.val.1) (if_neg u.property).symm

end KMST.RAM
