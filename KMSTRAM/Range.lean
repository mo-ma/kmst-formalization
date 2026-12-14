import KMSTRAM.Flat

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Driver
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {n : ι → Nat}

theorem Fast.range (h : Fast src x (fun i => .atom (n i))) (bound : Bound src n) :
    Fast src x (fun i => row Data.atom (List.range (n i))) := by
  let s (_ : ι) (k : Nat) := row Data.atom (List.range k).reverse
  have step : Fast (fun j : Steps n => src j.1) (fun j => s j.1 j.2.val)
      (fun j => s j.1 (j.2.val+1)) := by
    let l (j : Steps n) := (List.range j.2.val).reverse
    have len : Bound (fun j : Steps n => src j.1) (fun j => (l j).length) :=
      (bound.pull (fun j : Steps n => j.1)).mono (by
        intro j
        simp [l])
    have prev := Fast.id (fun j : Steps n => src j.1) (fun j => row Data.atom (l j))
    have next := Fast.cons (a := fun j => (l j).length) prev.length prev len
    exact next.congr (by intro j;simp [l,s,List.range_succ])
  have run := h.loop bound s (Fast.nil _ _ _) step
  unfold s at run
  exact (run.reverse (bound.mono (by simp))).congr (by intro i;simp)

theorem Bound.pow (h : Bound src n) (d : Nat) : Bound src (fun i => (n i)^d) := by
  obtain ⟨p,hp,le⟩ := h
  exact ⟨_,hp.pow d,fun i => Nat.pow_le_pow_left (le i) _⟩

theorem Bound.tuples (h : Bound src n) (d : Nat) :
    Bound src (fun i => (Driver.tuples (n i) d).length) :=
  ((h.add (.const _ 1)).pow d).mono (by simp [tuples_count])

theorem tuple_length {k d : Nat} {l : List Nat} (h : l ∈ tuples k d) : l.length ≤ d := by
  induction d generalizing l with
  | zero => simp [tuples] at h;subst l;simp
  | succ d ih =>
    rw [tuples] at h
    rcases List.mem_append.mp h with prev|step
    · exact Nat.le_succ_of_le (ih prev)
    obtain ⟨_,_,p⟩ := List.mem_flatMap.mp step
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp p
    exact Nat.succ_le_succ (ih ha)

theorem Fast.tuples (h : Fast src x (fun i => .atom (n i))) (bound : Bound src n) (d : Nat) :
    Fast src x (fun i => row (row Data.atom) (Driver.tuples (n i) d)) := by
  induction d with
  | zero => exact Fast.fixed _ _ (row (row Data.atom) [[]])
  | succ d ih =>
    let vs (i : ι) := List.range (n i)
    let ls (i : ι) := Driver.tuples (n i) d
    let f (i : ι) (v : Nat) := (ls i).map (v :: ·)
    have sz : Bound src (fun i => (vs i).length) := bound.mono (by simp [vs])
    have cnt : Bound src (fun i => (ls i).length) := bound.tuples d
    have size : Bound (fun j : Slots vs => src j.1)
        (fun j => (f j.1 (item vs j)).length) :=
      (cnt.pull (fun j : Slots vs => j.1)).mono (by simp [f])
    have go := (h.range bound).flatMap sz (row Data.atom) f size (by
      let env (j : Slots vs) := Data.pair (x j.1) (.atom (item vs j))
      let l (j : Slots vs) := ls j.1
      have prev := (Fast.id (fun j : Slots vs => src j.1) env).fst.comp
        (ih.pull (fun j : Slots vs => j.1))
      refine prev.map (cnt.pull (fun j : Slots vs => j.1)) (row Data.atom)
        (fun j a => item vs j :: a) ?_
      have arg := Fast.id (fun t : Slots l => src t.1.1)
        (fun t => .pair (env t.1) (row Data.atom (item l t)))
      exact Fast.cons (a := fun t => item vs t.1) arg.fst.snd arg.snd
        ((Bound.const _ d).mono (fun t => tuple_length (item_mem l t))))
    exact ih.append cnt go (sz.flat f size)

end KMST.RAM
