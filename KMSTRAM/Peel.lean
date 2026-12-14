import KMSTRAM.Boundary

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {a : ι → Tree} {z : ι → List Nat} {cs : ι → List Site}

def peelOnce (l : List Site) (u : List Nat) (b : Tree) :=
  match l.find? (removable u b) with
  | none => b
  | some c => restrict b (outside c.side)

theorem peel_succ (l : List Site) (u : List Nat) (m : Nat) (b : Tree) :
    (peel l u (m+1) b).1 = peelOnce l u (peel l u m b).1 := by
  induction m generalizing b with
  | zero =>
    rw [peel,peel]
    unfold peelOnce
    cases l.find? (removable u b) <;> rfl
  | succ m ih =>
    rw [peel]
    conv => rhs;rw [peel]
    cases h : l.find? (removable u b) with
    | none => dsimp only;rw [peelOnce,h]
    | some c => exact ih _

theorem peel_inside {d : Nat} {b : Tree} (h : Inside d b) (l : List Site) (u : List Nat)
    (m : Nat) :
    Inside d (peel l u m b).1 ∧ (peel l u m b).1.vertices.length ≤ b.vertices.length ∧
      (peel l u m b).1.edges.length ≤ b.edges.length := by
  induction m generalizing b with
  | zero => exact ⟨h,Nat.le_refl _,Nat.le_refl _⟩
  | succ m ih =>
    rw [peel]
    cases l.find? (removable u b) with
    | none => exact ⟨h,Nat.le_refl _,Nat.le_refl _⟩
    | some c =>
      obtain ⟨ok,vs,es⟩ := ih (h.shrink (outside c.side))
      exact ⟨ok,Nat.le_trans vs (List.length_filter_le _ _),
        Nat.le_trans es (List.length_filter_le _ _)⟩

theorem Fast.peelOnce (b : Fast src x (fun j => tree (a j)))
    (vsLen : Bound src (fun j => (a j).vertices.length))
    (esLen : Bound src (fun j => (a j).edges.length))
    (l : Fast src x (fun j => row (siteData (n j)) (cs j)))
    (len : Bound src (fun j => (cs j).length))
    (list : Fast src x (fun j => row Data.atom (z j))) (count : Bound src (fun j => (z j).length))
    (cap : Bound src n) (inside : ∀ j, Inside (n j) (a j))
    (valid : ∀ j, ∀ v ∈ z j, v < n j) :
    Fast src x (fun j => tree (RAM.peelOnce (cs j) (z j) (a j))) := by
  let v j := (cs j).find? (removable (z j) (a j))
  have pick := l.dfind len (fun j => removable (z j) (a j)) (by
    let ix (m : Slots cs) := m.1
    have arg := Fast.id (fun m : Slots cs => src m.1)
      (fun m => .pair (x m.1) (siteData (n m.1) (item cs m)))
    have clear := arg.snd.clearOf (cap.pull ix) (arg.fst.comp (list.pull ix))
      (count.pull ix) (fun m => valid m.1)
    have num := arg.snd.boundary (cap.pull ix) (arg.fst.comp (b.pull ix))
      (esLen.pull ix) (fun m => inside m.1)
    exact (clear.and (Decides.eq num (Fast.const _ _ 1))).congr (by simp [ix,removable]))
  refine pick.dsome.casesOn ?_ ?_
  · let ix (m : Present v) := m.val
    have h := (pick.pull ix).dget (fun m => m.property)
    refine ((b.pull ix).restrict (vsLen.pull ix) (esLen.pull ix) h
      (cap.pull ix) (fun m => inside m.val)).congr ?_
    intro m
    have eq := payload_eq v m
    unfold v at eq
    conv => rhs;rw [RAM.peelOnce,eq]
    rfl
  · refine (b.pull (fun m : {j // ¬(v j).isSome} => m.val)).congr ?_
    intro m
    have eq := Option.not_isSome_iff_eq_none.mp m.property
    unfold v at eq
    rw [RAM.peelOnce,eq]

theorem Fast.peelFor (b : Fast src x (fun j => tree (a j)))
    (l : Fast src x (fun j => row (siteData (n j)) (cs j)))
    (list : Fast src x (fun j => row Data.atom (z j))) (cap : Bound src n) (order : Counter src x k)
    (s : Space src x) (inside : ∀ j, Inside (n j) (a j))
    (valid : ∀ j, ∀ v ∈ z j, v < n j) :
    Fast src x (fun j => tree (Growth.peel (cs j) (z j) (k j) (a j)).1) := by
  let state j m := (Growth.peel (cs j) (z j) m (a j)).1
  let ix (m : Steps k) := m.1
  have ok (m : Steps k) := peel_inside (inside m.1) (cs m.1) (z m.1) m.2.val
  refine order.run.iterate order.bound tree state b ?_
  have arg := Fast.id (fun m : Steps k => src m.1)
    (fun m => .pair (x m.1) (tree (state m.1 m.2.val)))
  refine (arg.snd.peelOnce (((b.fst.len s).pull ix).mono (fun m => (ok m).2.1))
    (((b.snd.len s).pull ix).mono (fun m => (ok m).2.2))
    (arg.fst.comp (l.pull ix)) ((l.dlen s).pull ix)
    (arg.fst.comp (list.pull ix)) ((list.len s).pull ix) (cap.pull ix)
    (fun m => (ok m).1) (fun m => valid m.1)).congr ?_
  intro m
  unfold state
  rw [peel_succ]

theorem Fast.peel (b : Fast src x (fun j => tree (a j)))
    (l : Fast src x (fun j => row (siteData (n j)) (cs j)))
    (list : Fast src x (fun j => row Data.atom (z j))) (order : Counter src x n)
    (s : Space src x) (inside : ∀ j, Inside (n j) (a j))
    (valid : ∀ j, ∀ v ∈ z j, v < n j) :
    Fast src x (fun j => tree (Growth.peel (cs j) (z j) (n j) (a j)).1) :=
  b.peelFor l list order.bound order s inside valid

theorem Problem.pruned (r : Problem src x i) (ok : ∀ j, (i j).fixed ⊆ (i j).vertices) :
    Fast src x (fun j => tree (Growth.pruned (i j))) :=
  r.raw.peel r.inactive r.fixed r.orderRun r.space
    (fun j => ⟨fun _ h => List.mem_range.mp h,
      fun e he => (i j).G.endpoints e (((run_spec (i j)).1.tight e he).1)⟩)
    (fun j _ h => List.mem_range.mp (ok j h))

theorem Fast.orderTree (b : Fast src x (fun j => tree (a j)))
    (root : Fast src x (fun j => .atom (k j))) (s : Space src x) :
    Fast src x (fun j => tree (Growth.orderTree (a j) (k j))) :=
  b.snd.extract (b.snd.len s) b.fst.length (b.fst.len s) root

end KMST.RAM
