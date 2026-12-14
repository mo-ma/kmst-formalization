import KMSTRAM.DirectionRun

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

theorem least_rat (xs : List Rat) : Support.least xs = KMST.Test.least id xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [Support.least,ih,KMST.Test.least]
    cases KMST.Test.least id xs with
    | none => rfl
    | some v =>
      simp only [id]
      split <;> rfl

theorem Fast.shift (data : Fast src x (fun j => row (weighted (weighted (e j))) (moves j)))
    (s : Space src x) : Fraction src x (fun j => Support.shift (moves j)) := by
  have filt := data.dfilter s (fun _ w => decide (0 < w.mass)) (by
    have val := Fast.id (fun m : Slots moves => src m.1)
      (fun m => .pair (x m.1) (weighted (weighted (e m.1)) (item moves m)))
    exact (Decides.price (Fraction.const _ _ 0) (val.snd.snd.price (data.dslots s))).congr (by simp))
  let xs j := (moves j).filter (fun w => decide (0 < w.mass))
  have val := Fast.id (fun m : Slots xs => src m.1)
    (fun m => .pair (x m.1) (weighted (weighted (e m.1)) (item xs m)))
  have room := filt.dslots s
  have ratios := filt.dmap (filt.dlen s) (fun _ => fraction) (fun _ w => w.item.mass / w.mass)
    ((val.snd.fst.snd.price room).div (val.snd.snd.price room)).run
  have least := ratios.least s (fun _ => _root_.id) (by exact (Fast.id _ _).snd)
  have cost := least.defaultVal (a := fun _ => 0) (Fast.fixed _ _ _)
  exact (cost.congr (z := fun j => fraction (Support.shift (moves j)))
    (by intro j;dsimp only;rw [Support.shift,least_rat];rfl)).price s

theorem Fast.trim (list : Fast src x (fun j => row (weighted (e j)) (xs j))) (s : Space src x) :
    Fast src x (fun j => row (weighted (e j)) (Support.trim (xs j))) := by
  have val := Fast.id (fun m : Slots xs => src m.1)
    (fun m => .pair (x m.1) (weighted (e m.1) (item xs m)))
  have test := Decides.priceEq (val.snd.snd.price (list.dslots s)) (Fraction.const _ _ 0)
  exact list.dfilter s (fun _ w => decide (w.mass ≠ 0)) (test.neg.congr (by simp))

theorem Fast.slide (data : Fast src x (fun j => row (weighted (weighted (e j))) (moves j)))
    (s : Space src x) :
    Fast src x (fun j => row (weighted (e j))
      (Support.trim ((moves j).map (Support.slide (Support.shift (moves j)))))) := by
  let ix (m : Slots moves) := m.1
  have val := Fast.id (fun m : Slots moves => src m.1)
    (fun m => .pair (x m.1) (weighted (weighted (e m.1)) (item moves m)))
  have room := data.dslots s
  have t := ((data.shift s).pull ix).comp val.fst
  have mass := (val.snd.fst.snd.price room).sub (t.mul (val.snd.snd.price room))
  have vals := data.dmap (data.dlen s) (fun j => weighted (e j))
    (fun j => Support.slide (Support.shift (moves j))) (val.snd.fst.fst.pair mass.run)
  exact vals.trim s

def tagged (e : α → Data) (fs : List (α → Rat)) (a : α) := col e (Support.pack fs a)

theorem Fast.compressStep
    (list : Fast src x (fun j => row (weighted (tagged (e j) (fs j))) (xs j)))
    (s : Space src x) (foot : Foot src (fun j => row (weighted (tagged (e j) (fs j))) (xs j)))
    (num : Fast src x (fun j => .atom (fs j).length)) (cap : Bound src m)
    (fit : ∀ j, Bit.CoordinatesFit (m j) (fs j) (xs j))
    (large : ∀ j, (fs j).length < (xs j).length) :
    Fast src x (fun j => row (weighted (tagged (e j) (fs j))) (Support.step (fs j) (xs j))) := by
  have arg := Fast.id (fun u : Slots xs => src u.1)
    (fun u => .pair (x u.1) (weighted (tagged (e u.1) (fs u.1)) (item xs u)))
  have mat := list.dmap (list.dlen s) (fun j => col (weighted (tagged (e j) (fs j))))
    (fun j => Support.pack (axes (fs j))) (by
      refine (arg.snd.pair arg.snd.fst.snd).congr ?_
      intro u
      simp [col,Support.pack,axes,List.map_map,Function.comp_def])
  have nm := num.congr (z := fun j => .atom (axes (fs j)).length) (by simp [axes])
  refine (list.direction s foot nm mat cap ?_ (by simpa [axes] using large)).slide s
  intro j
  obtain ⟨d,pos,b,valid⟩ := fit j
  refine ⟨d,pos,b,?_⟩
  intro f hf w hw
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact valid g hg _ (List.mem_map_of_mem hw)

end KMST.RAM
