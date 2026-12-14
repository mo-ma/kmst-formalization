import KMSTRAM.HistorySize

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth
set_option autoImplicit false

structure Counter {ι : Type} (src : ι → List Nat) (x : ι → Data) (a : ι → Nat) : Prop where
  run : Fast src x (fun j => .atom (a j))
  bound : Bound src a

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {a b : ι → Nat} {f : ι → Rat} {l : ι → List Rat} {i : ι → Input}
  {p q : ι → Search.Form}

namespace Counter

theorem pull (h : Counter src x a) (r : κ → ι) :
    Counter (fun j => src (r j)) (fun j => x (r j)) (fun j => a (r j)) :=
  ⟨h.run.pull r,h.bound.pull r⟩

theorem comp (h : Counter src x a) (z : Fast src y x) : Counter src y a :=
  ⟨z.comp h.run,h.bound⟩

theorem const (src : ι → List Nat) (x : ι → Data) (v : Nat) :
    Counter src x (fun _ => v) := ⟨Fast.const _ _ v,Bound.const _ v⟩

theorem add (l : Counter src x a) (r : Counter src x b) :
    Counter src x (fun j => a j+b j) :=
  ⟨l.run.add r.run l.bound r.bound,l.bound.add r.bound⟩

theorem mul (l : Counter src x a) (r : Counter src x b) :
    Counter src x (fun j => a j*b j) :=
  ⟨l.run.mul r.run l.bound r.bound,l.bound.mul r.bound⟩

theorem sub (l : Counter src x a) (r : Counter src x b) :
    Counter src x (fun j => a j-b j) :=
  ⟨l.run.sub r.run l.bound,l.bound.mono (fun _ => Nat.sub_le _ _)⟩

theorem bits (l : Counter src x a) (r : Counter src x b) :
    Counter src x (fun j => Search.bits (a j) (b j)) := by
  have z := (l.add r).add (.const _ _ 1)
  simp only [Search.bits,Nat.pow_two]
  exact (const _ _ 100).mul (z.mul z)

theorem rounds (l : Counter src x a) (r : Counter src x b) :
    Counter src x (fun j => Search.rounds (a j) (b j)) :=
  ((const _ _ 2).mul (l.bits r)).add (.const _ _ 1)

end Counter

theorem Value.bitCount (h : Value src x a) :
    Counter src x (fun j => (a j).log2+1) := by
  have w := h.run.width
  refine ⟨(w.choose (Fast.const _ _ 1) w).congr ?_,(h.size.add (.const _ 1)).mono ?_⟩
  · intro j
    rw [width_bits]
    simp only [width_eq_zero]
    split <;> rfl
  · intro j
    rw [width_bits]
    split <;> omega

theorem Fraction.digits (h : Fraction src x f) :
    Counter src x (fun j => Param.width (f j)) := h.num.abs.bitCount.add h.den.bitCount

theorem Fast.digits (h : Fast src x (fun j => row fraction (l j))) (s : Space src x) :
    Counter src x (fun j => Param.digits (l j)) := by
  obtain ⟨d,cap,small⟩ := h.uniform s
  have len := h.len s
  have top := (Bound.const src 2).mul (cap.add (Bound.const _ 1))
  refine ⟨h.suffix len (fun _ rs => .atom (Param.digits rs)) (Fast.const _ _ 0) ?_,
    (len.mul top).mono (fun j => Bit.data_size (small j))⟩
  let ix (m : Slots l) := m.1
  have arg := Fast.id (fun m : Slots l => src m.1)
    (fun m => .pair (x m.1) (.pair (row fraction (item l m :: after l m))
      (.atom (Param.digits (after l m)))))
  have head : Fraction _ _ (item l) := ⟨arg.snd.fst.uncons.fst,
    Precision.of_small (cap.pull ix) (fun m => small _ _ (item_mem l m))⟩
  have rest := (len.after.mul (top.pull ix)).mono (v := fun m => Param.digits (after l m))
    (fun m => Bit.data_size (fun _ hv => small _ _ (after_sub l m hv)))
  exact head.digits.run.add arg.snd.snd head.digits.bound rest

theorem Problem.orderRun (h : Problem src x i) : Counter src x (fun j => (i j).G.n) :=
  ⟨h.data.fst.fst,h.order⟩

theorem Problem.precision (h : Problem src x i) (price : Fast src x (fun j => form (p j)))
    (cut : Fast src x (fun j => form (q j))) :
    Counter src x (fun j => Param.precision (i j) (p j) (q j)) := by
  have es := h.data.fst.snd
  have weights := es.map (es.len h.space) fraction (fun _ => Edge.weight)
    (by exact (Fast.id _ _).snd.snd.snd)
  have ds := Fast.cons (a := fun j => (q j).slope) cut.snd weights (weights.len h.space)
  have cs := Fast.cons (a := fun j => (q j).base) cut.fst ds (ds.len h.space)
  have bs := Fast.cons (a := fun j => (p j).slope) price.snd cs (cs.len h.space)
  have all := Fast.cons (a := fun j => (p j).base) price.fst bs (bs.len h.space)
  exact all.digits h.space

end KMST.RAM
