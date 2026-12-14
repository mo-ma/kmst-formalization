import KMSTRAM.Residual

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {u : ι → Input} {B z q : ι → Rat} {b : ι → Bool} {r : ι → Search.Result}
  {a : ι → Tree} {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel}

open Second Purchase

variable {G : ι → Graph} {T : ι → Table} {es : ι → List Edge} {e : ι → Edge}
  {v : ι → Nat} {l : ι → List Part} {d f : ι → Part}

def partsTable (n : Nat) (U : Table) := row partData ((List.range n).map U)

theorem Fast.unitPart (key : Fast src x (fun j => .atom (v j))) :
    Fast src x (fun j => partData (Purchase.unitPart (v j))) :=
  key.pair ((Fast.single (a := v) (e := Data.atom) key).pair (Fast.nil _ _ edge))

theorem Fast.partCost (h : Fast src x (fun j => partData (d j))) (s : Space src x) :
    Fraction src x (fun j => (d j).cost) :=
  h.snd.snd.total s (fun _ => Edge.weight) (by exact (Fast.id _ _).snd.snd.snd)

theorem Fast.joinPart (key : Fast src x (fun j => edge (e j)))
    (h : Fast src x (fun j => partData (d j))) (g : Fast src x (fun j => partData (f j)))
    (s : Space src x) :
    Fast src x (fun j => partData (Purchase.join (e j) (d j) (f j))) := by
  have vs := h.snd.fst.append (h.snd.fst.len s) g.snd.fst (g.snd.fst.len s)
  have rest := h.snd.snd.append (h.snd.snd.len s) g.snd.snd (g.snd.snd.len s)
  exact key.fst.pair (vs.pair (Fast.cons (a := e) key rest (rest.len s)))

theorem Fast.tableOrder (h : Fast src x (fun j => partsTable (n j) (T j))) (s : Space src x) :
    Counter src x n := by
  unfold partsTable at h
  exact ⟨h.length.congr (by simp),(h.len s).mono (by simp)⟩

theorem Fast.getPart (h : Fast src x (fun j => partsTable (n j) (T j))) (s : Space src x)
    (key : Fast src x (fun j => .atom (v j))) (good : ∀ j, v j < n j) :
    Fast src x (fun j => partData (T j (v j))) := by
  unfold partsTable at h
  exact (h.nth key (h.len s) (by simpa using good)).congr (by simp)

theorem Fast.storePart (h : Fast src x (fun j => partsTable (n j) (T j))) (s : Space src x)
    (key : Fast src x (fun j => .atom (v j))) (val : Fast src x (fun j => partData (d j))) :
    Fast src x (fun j => partsTable (n j) (store (T j) (v j) (d j))) := by
  let vs j := List.range (n j)
  let ix (m : Slots vs) := m.1
  have order := h.tableOrder s
  have list := order.run.range order.bound
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have test := Decides.eq arg.snd (arg.fst.comp (key.pull ix))
  have old := (arg.fst.comp (h.pull ix)).getPart (list.slots s) arg.snd
    (fun m => List.mem_range.mp (item_mem vs m))
  exact list.map (list.len s) partData (fun j => store (T j) (v j) (d j))
    (test.select partData (arg.fst.comp (val.pull ix)) old)

theorem Counter.unitTable (h : Counter src x n) :
    Fast src x (fun j => partsTable (n j) unitPart) :=
  (h.run.range h.bound).map (h.bound.mono (by simp)) partData (fun _ => unitPart)
    (by exact (Fast.id _ _).snd.unitPart)

theorem Foot.part (g : GraphSize src G) (cap : Bound src n)
    (ok : ∀ j, Limited (G j) (n j) (d j)) :
    Foot src (fun j => partData (d j)) := by
  obtain ⟨m,lim,small⟩ := g.prices
  have vs := Foot.nats (ns := fun j => (d j).nodes)
    ((cap.add (.const _ 1)).mono (by intro j;rw [(ok j).size];exact Nat.succ_le_succ (ok j).count))
  have es := Foot.edges (es := fun j => (d j).edges) lim (cap.mono (fun j => (ok j).count))
    (fun j e he => small j e ((ok j).inside he))
  exact (Foot.atom _ _).pair (vs.pair es)

theorem Foot.table (g : GraphSize src G) (cap : Bound src n)
    (ok : ∀ j v, Limited (G j) (n j) (T j v)) :
    Foot src (fun j => partsTable (G j).n (T j)) := by
  let rows j := (List.range (G j).n).map (T j)
  let ix (m : Slots rows) := m.1
  refine Foot.list (e := partData) (xs := rows) (g.vertices.mono (by simp [rows])) ?_
  refine Foot.part (d := item rows) (g.pull ix) (cap.pull ix) ?_
  intro m
  obtain ⟨v,_,eq⟩ := List.mem_map.mp (item_mem rows m)
  rw [← eq]
  exact ok m.1 v

end KMST.RAM
