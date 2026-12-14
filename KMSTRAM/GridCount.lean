import KMSTRAM.Wave

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {G H : ι → Graph} {M : Nat} {us vs : ι → List Nat} {v r : ι → Nat}
  {a : ι → Tree} {es : ι → List Edge} {q : ι → KMST.Test.Scale}
  {E : ι → PrizeFlow.Set} {c : ι → PrizeFlow.Connection} {l : ι → PrizeFlow.Labels}

variable {s : ι → SweepJob} {a₀ : ι → Test.Slot} {o : ι → PrizeFlow.Labels}

theorem Counter.congr (a : Counter src x n) (eq : ∀ j, n j = k j) :
    Counter src x k := funext eq ▸ a

theorem Counter.binaryCount (a : Counter src x n) : Counter src x (fun j => (n j).log2+1) :=
  (a.run.fromSmall a.bound).bitCount

theorem edge_ranges (es : List Edge) :
    (es.flatMap (fun e => List.range (KMST.bits e.encode))).length = KMST.bits (es.flatMap Edge.encode) := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_range,ih,bits_append]

theorem GraphRun.edgeCount (h : GraphRun src x G) :
    Counter src x (fun j => KMST.bits ((G j).edges.flatMap Edge.encode)) := by
  let xs j := (G j).edges
  let ix (m : Slots xs) := m.1
  let inp (m : Slots xs) := (x m.1).pair (edge (item xs m))
  have list := h.data.snd
  have arg := Fast.id (fun m : Slots xs => src m.1) inp
  have room := list.slots h.space
  have ok (m : Slots xs) := (G m.1).endpoints _ (item_mem xs m)
  have u : Counter (fun m : Slots xs => src m.1) inp (fun m => (item xs m).u) :=
    ⟨arg.snd.fst,(h.order.pull ix).mono (fun m => Nat.le_of_lt (ok m).1)⟩
  have v : Counter (fun m : Slots xs => src m.1) inp (fun m => (item xs m).v) :=
    ⟨arg.snd.snd.fst,(h.order.pull ix).mono (fun m => Nat.le_of_lt (ok m).2)⟩
  have wt := (arg.snd.snd.snd.price room).digits
  have count : Counter (fun m : Slots xs => src m.1) inp
      (fun m => KMST.bits (item xs m).encode) :=
    (u.binaryCount.add (v.binaryCount.add wt)).congr
      (by intro m;simp [KMST.bits,Edge.encode,Param.width])
  have all := list.dflatMap h.space (fun _ => Data.atom) (fun _ e => List.range (KMST.bits e.encode))
    (count.run.range count.bound)
  exact (Counter.mk all.length (all.len h.space)).congr (fun _ => edge_ranges _)

theorem GraphRun.precision (h : GraphRun src x G) :
    Counter src x (fun j => Test.precision (G j)) := by
  have edges : Counter src x (fun j => (G j).edges.length) := ⟨h.data.snd.length,h.size.edges⟩
  exact h.count.binaryCount.add (((Counter.const _ _ 0).binaryCount).add
    (edges.binaryCount.add h.edgeCount))

theorem range_div (n d : Nat) (hd : 0 < d) :
    ((List.range n).filter (fun i => decide ((i+1)*d ≤ n))) = List.range (n/d) := by
  suffices ∀ m, (List.range m).filter (fun i => decide ((i+1)*d ≤ n)) = List.range (min m (n/d)) by
    simpa [Nat.min_eq_right (Nat.div_le_self n d)] using this n
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.filter_append,ih]
    by_cases h : (m+1)*d ≤ n
    · have lt := (Nat.le_div_iff_mul_le hd).mpr h
      rw [Nat.min_eq_left lt,Nat.min_eq_left (Nat.le_of_succ_le lt),List.range_succ]
      simp [h]
    · have le : n/d ≤ m := Nat.le_of_not_gt (fun p => h ((Nat.le_div_iff_mul_le hd).mp p))
      rw [Nat.min_eq_right le,Nat.min_eq_right (Nat.le.step le)]
      simp [h]

theorem Counter.quotient (a : Counter src x n) (s : Space src x) (d : Nat) (hd : 0 < d) :
    Counter src x (fun j => n j/d) := by
  let xs j := List.range (n j)
  let ix (m : Slots xs) := m.1
  have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (.atom (item xs m)))
  have v : Counter (fun m : Slots xs => src m.1)
      (fun m => .pair (x m.1) (.atom (item xs m))) (item xs) :=
    ⟨arg.snd,(a.bound.pull ix).mono (fun m => Nat.le_of_lt (List.mem_range.mp (item_mem xs m)))⟩
  have cmp := Decides.le ((v.add (.const _ _ 1)).mul (.const _ _ d)).run (arg.fst.comp (a.run.pull ix))
  have vals := (a.run.range a.bound).dfilter s (fun j i => decide ((i+1)*d ≤ n j))
    (cmp.congr (by simp [ix,xs]))
  exact (Counter.mk vals.length (vals.len s)).congr (by intro j;rw [range_div _ _ hd,List.length_range])

end KMST.RAM
