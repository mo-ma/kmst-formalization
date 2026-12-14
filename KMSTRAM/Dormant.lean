import KMSTRAM.Blocks

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {q : ι → Phase} {v : ι → Nat}

def phase (n : Nat) (a : Phase) :=
  Data.pair (labels n a.label) (.pair (row Data.atom a.leaders) (fraction a.duration))

theorem Problem.raw (r : Problem src x i) :
    Fast src x (fun j => tree (Growth.raw (i j))) := by
  refine (r.vertices.pair r.ordinary.past.snd.snd.fst).congr ?_
  intro j
  rw [Growth.raw,← ordinary_eq]
  rfl

theorem Problem.phases (r : Problem src x i) :
    Fast src x (fun j => row (phase (i j).G.n) (run (i j)).phases) := by
  let l j := (RAM.ordinary (i j)).phases
  have list := r.ordinary.past.snd.snd.snd
  have arg := Fast.id (fun m : Slots l => src m.1)
    (fun m => .pair (x m.1) (interval (i m.1).G.n (item l m)))
  have duration := arg.snd.snd.snd.eval (.const _ _ 0) (list.dslots r.space)
  have val := list.dmap (list.dlen r.space) (fun j => phase (i j).G.n)
    (fun _ a => a.eval 0) (arg.snd.fst.pair (arg.snd.snd.fst.pair duration.run))
  exact val.congr (by intro j;rw [← ordinary_eq];rfl)

theorem leaders_valid (a : Input) :
    ∀ p ∈ (run a).phases, ∀ u ∈ p.leaders, u < a.G.n := by
  have loop (n : Nat) (s : State)
      (ok : ∀ p ∈ s.phases, ∀ u ∈ p.leaders, u < a.G.n) :
      ∀ p ∈ (Growth.iterate a n s).phases, ∀ u ∈ p.leaders, u < a.G.n := by
    induction n generalizing s with
    | zero => exact ok
    | succ n ih =>
      rw [Growth.iterate]
      cases ev : Growth.next a s with
      | none => exact ok
      | some b =>
        apply ih
        exact List.forall_mem_cons.mpr
          ⟨fun _ hu => List.mem_range.mp (List.mem_filter.mp hu).1,ok⟩
  exact loop _ initial (by simp [initial])

theorem Fast.group (r : Fast src x (fun j => phase (n j) (q j)))
    (order : Counter src x n) (key : Fast src x (fun j => .atom (v j)))
    (ok : ∀ j, v j < n j) :
    Fast src x (fun j => siteData (n j) ((q j).group (v j))) := by
  let vs j := List.range (n j)
  let ix (m : Slots vs) := m.1
  have list := order.run.range order.bound
  have col := r.fst.labelAt order.bound key ok
  refine key.pair (list.filter (order.bound.mono (by simp))
    (fun j => ((q j).group (v j)).side) ?_)
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have cur := (arg.fst.comp (r.fst.pull ix)).labelAt (order.bound.pull ix)
    arg.snd (fun m => List.mem_range.mp (item_mem vs m))
  exact (Decides.eq cur (arg.fst.comp (col.pull ix))).congr (by simp [Phase.group,ix,vs])

theorem Fast.idle (r : Fast src x (fun j => phase (n j) (q j)))
    (s : Space src x) (cap : Bound src n) (key : Fast src x (fun j => .atom (v j)))
    (ok : ∀ j, v j < n j) (valid : ∀ j, ∀ u ∈ (q j).leaders, u < n j) :
    Decides src x (fun j => (q j).idle (v j)) := by
  let ls j := (q j).leaders
  let ix (m : Slots ls) := m.1
  have pos := Decides.price (.const _ _ 0) (r.snd.snd.price s)
  have col := r.fst.labelAt cap key ok
  have list := r.snd.fst
  have arg := Fast.id (fun m : Slots ls => src m.1) (fun m => .pair (x m.1) (.atom (item ls m)))
  have cur := (arg.fst.comp (r.fst.pull ix)).labelAt (cap.pull ix)
    arg.snd (fun m => valid m.1 _ (item_mem ls m))
  have hit := Decides.any list (list.len s)
    (fun j u => (q j).label u = (q j).label (v j)) (Decides.eq cur (arg.fst.comp (col.pull ix)))
  exact (pos.and hit.neg).congr (by simp [Phase.idle])

theorem Problem.groups (r : Problem src x i) (z : Fast src x (fun j => phase (i j).G.n (q j)))
    (valid : ∀ j, ∀ u ∈ (q j).leaders, u < (i j).G.n) :
    Fast src x (fun j => row (siteData (i j).G.n) ((q j).inactive (i j))) := by
  let vs j := (i j).vertices
  let ix (m : Slots vs) := m.1
  have list := r.vertices
  have sub := list.filter (list.len r.space) (fun j => (q j).idle) (by
    have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
    exact (arg.fst.comp (z.pull ix)).idle (list.slots r.space) (r.order.pull ix)
      arg.snd (fun m => List.mem_range.mp (item_mem vs m)) (fun m => valid m.1))
  let us j := (vs j).filter (q j).idle
  let jj (m : Slots us) := m.1
  have arg := Fast.id (fun m : Slots us => src m.1) (fun m => .pair (x m.1) (.atom (item us m)))
  refine sub.dmap (sub.len r.space) (fun j => siteData (i j).G.n) (fun j => (q j).group) ?_
  exact (arg.fst.comp (z.pull jj)).group ((r.orderRun.pull jj).comp arg.fst)
    arg.snd (fun m => List.mem_range.mp (List.mem_filter.mp (item_mem us m)).1)

theorem Problem.inactive (r : Problem src x i) :
    Fast src x (fun j => row (siteData (i j).G.n) (Growth.inactive (i j))) := by
  let ls j := (run (i j)).phases
  let ix (m : Slots ls) := m.1
  have arg := Fast.id (fun m : Slots ls => src m.1)
    (fun m => .pair (x m.1) (phase (i m.1).G.n (item ls m)))
  have sub := (r.pull ix).comp arg.fst (r.phases.dslots r.space)
  exact r.phases.dflatMap r.space (fun j => siteData (i j).G.n)
    (fun j a => a.inactive (i j))
    (sub.groups arg.snd (fun m => leaders_valid _ _ (item_mem ls m)))

end KMST.RAM
