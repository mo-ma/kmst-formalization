import KMSTRAM.Dormant

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {a : ι → Tree} {z : ι → List Nat} {c : ι → Site} {e : ι → Edge}

structure Inside (n : Nat) (t : Tree) : Prop where
  valid : ∀ v ∈ t.vertices, v < n
  ends : ∀ e ∈ t.edges, e.u < n ∧ e.v < n

theorem Inside.shrink {m : Nat} {b : Tree} (h : Inside m b) (f : Nat → Bool) :
    Inside m (restrict b f) :=
  ⟨fun v hv => h.valid v (List.mem_filter.mp hv).1,
    fun e he => h.ends e (List.mem_filter.mp he).1⟩

theorem Fast.cross (h : Fast src x (fun j => siteData (n j) (c j))) (cap : Bound src n)
    (f : Fast src x (fun j => edge (e j)))
    (ends : ∀ j, (e j).u < n j ∧ (e j).v < n j) :
    Decides src x (fun j => crosses (e j) (c j)) := by
  have l := h.testSide cap f.fst (fun j => (ends j).1)
  have r := h.testSide cap f.snd.fst (fun j => (ends j).2)
  refine ((l.and r.neg).or (l.neg.and r)).congr ?_
  intro j
  unfold crosses
  cases (c j).side (e j).u <;> cases (c j).side (e j).v <;> simp

theorem Fast.clearOf (h : Fast src x (fun j => siteData (n j) (c j))) (cap : Bound src n)
    (list : Fast src x (fun j => row Data.atom (z j))) (len : Bound src (fun j => (z j).length))
    (valid : ∀ j, ∀ v ∈ z j, v < n j) :
    Decides src x (fun j => ¬(z j).any (c j).side) := by
  let ix (m : Slots z) := m.1
  have arg := Fast.id (fun m : Slots z => src m.1) (fun m => .pair (x m.1) (.atom (item z m)))
  have hit := (arg.fst.comp (h.pull ix)).testSide (cap.pull ix)
    arg.snd (fun m => valid m.1 _ (item_mem z m))
  exact (Decides.any list len (fun j v => (c j).side v) hit).neg.congr (by simp)

theorem Fast.boundary (h : Fast src x (fun j => siteData (n j) (c j))) (cap : Bound src n)
    (b : Fast src x (fun j => tree (a j))) (len : Bound src (fun j => (a j).edges.length))
    (inside : ∀ j, Inside (n j) (a j)) :
    Fast src x (fun j => .atom (Growth.boundary (c j) (a j).edges)) := by
  let es j := (a j).edges
  let ix (m : Slots es) := m.1
  have arg := Fast.id (fun m : Slots es => src m.1) (fun m => .pair (x m.1) (edge (item es m)))
  have hit := (arg.fst.comp (h.pull ix)).cross (cap.pull ix) arg.snd
    (fun m => (inside m.1).ends _ (item_mem es m))
  exact (b.snd.filter len (fun j f => crosses f (c j)) hit).length.congr
    (by simp [Growth.boundary,List.countP_eq_length_filter])

theorem Fast.restrict (b : Fast src x (fun j => tree (a j)))
    (vsLen : Bound src (fun j => (a j).vertices.length))
    (esLen : Bound src (fun j => (a j).edges.length))
    (h : Fast src x (fun j => siteData (n j) (c j))) (cap : Bound src n)
    (inside : ∀ j, Inside (n j) (a j)) :
    Fast src x (fun j => tree (Growth.restrict (a j) (outside (c j).side))) := by
  let vs j := (a j).vertices
  let es j := (a j).edges
  have l := b.fst.filter vsLen (fun j => outside (c j).side) (by
    let ix (m : Slots vs) := m.1
    have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
    have val := (arg.fst.comp (h.pull ix)).testSide (cap.pull ix) arg.snd
      (fun m => (inside m.1).valid _ (item_mem vs m))
    exact val.neg.congr (by simp [ix,vs,outside]))
  refine l.pair (b.snd.filter esLen (fun j => internal (outside (c j).side)) ?_)
  let ix (m : Slots es) := m.1
  have arg := Fast.id (fun m : Slots es => src m.1) (fun m => .pair (x m.1) (edge (item es m)))
  have site := arg.fst.comp (h.pull ix)
  have ok (m : Slots es) := (inside m.1).ends _ (item_mem es m)
  have u := site.testSide (cap.pull ix) arg.snd.fst (fun m => (ok m).1)
  have v := site.testSide (cap.pull ix) arg.snd.snd.fst (fun m => (ok m).2)
  exact (u.neg.and v.neg).congr (by simp [internal,outside,ix,es])

end KMST.RAM
