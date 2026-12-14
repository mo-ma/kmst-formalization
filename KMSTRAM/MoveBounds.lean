import KMSTRAM.ExchangeStep

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {a b : ι → Tree} {f g : ι → Edge} {cs : ι → List Site} {c : ι → Site}
  {m : ι → Closure.Move}

open Closure

theorem Fast.edgeRoom {es : ι → List Edge} (l : Fast src x (fun j => row edge (es j))) (s : Space src x) :
    ∃ d, Bound src d ∧ ∀ j, ∀ e ∈ es j, Bit.Small (d j) e.weight := by
  have vals := l.map (l.len s) fraction (fun _ => Edge.weight) (by exact (Fast.id _ _).snd.snd.snd)
  obtain ⟨d,cap,small⟩ := vals.uniform s
  exact ⟨d,cap,fun j e he => small j _ (List.mem_map.mpr ⟨_,he,rfl⟩)⟩

theorem Foot.edges {es : ι → List Edge} (cap : Bound src n)
    (len : Bound src (fun j => (es j).length))
    (ok : ∀ j, ∀ e ∈ es j, Bit.Small (n j) e.weight) :
    Foot src (fun j => row edge (es j)) := by
  let ix (m : Slots es) := m.1
  have small : Precision (fun m : Slots es => src m.1) (fun m => (item es m).weight) :=
    Precision.of_small (cap.pull ix) (fun m => ok m.1 _ (item_mem es m))
  exact Foot.list (e := edge) len ((Foot.atom _ _).pair ((Foot.atom _ _).pair (Foot.price small)))

theorem selected {F R : Tree} {H : List Site} {u : Move} (h : selectMove R H F = some u) :
    u.source = F ∧ u.drop ∈ F.edges ∧ u.add ∈ R.edges := by
  unfold selectMove at h
  cases hit : F.edges.find? (unwanted R) with
  | none => rw [hit] at h;contradiction
  | some f =>
    rw [hit] at h
    dsimp only [Option.bind] at h
    cases key : insertPick F R H f with
    | none => rw [key] at h;contradiction
    | some g =>
      rw [key] at h
      cases h
      exact ⟨rfl,List.mem_of_find?_eq_some hit,List.mem_of_find?_eq_some key⟩

structure Within (F R U : Tree) : Prop where
  same : U.vertices = F.vertices
  len : U.edges.length = F.edges.length
  sub : U.edges ⊆ F.edges ++ R.edges

theorem Within.refl (F R : Tree) : Within F R F :=
  ⟨rfl,rfl,fun _ h => List.mem_append_left _ h⟩

variable {F R U : Tree} {H : List Site} {u : Move} {N : Nat}

theorem Within.next (h : Within F R U) (eq : selectMove R H U = some u) :
    Within F R u.dest := by
  obtain ⟨rfl,drop,added⟩ := selected eq
  refine ⟨h.same,?_,?_⟩
  · rw [← h.len]
    exact (List.perm_cons_erase drop).length_eq.symm
  · intro e he
    rcases List.mem_cons.mp he with rfl|rest
    · exact List.mem_append_right _ added
    · exact h.sub (List.mem_of_mem_erase rest)

theorem within_iter (F R : Tree) (H : List Site) (k : Nat) :
    Within F R (advanceN (advanceMove R H) F k) := by
  induction k with
  | zero => exact Within.refl _ _
  | succ k ih =>
    rw [advanceN,advanceMove]
    cases eq : selectMove R H (advanceN (advanceMove R H) F k) with
    | none => exact ih
    | some => exact ih.next eq

theorem Within.inside (h : Within F R U) (a : Inside N F) (b : Inside N R) : Inside N U := by
  refine ⟨by rw [h.same];exact a.valid,?_⟩
  intro e he
  exact (List.mem_append.mp (h.sub he)).elim (a.ends _) (b.ends _)

structure MoveOK (n : Nat) (m : Move) : Prop where
  left : Inside n m.source
  right : Inside n m.dest
  add : m.add.u < n ∧ m.add.v < n
  drop : m.drop.u < n ∧ m.drop.v < n

theorem moves_ok {k' : Nat} (h : Inside N F) (r : Inside N R) (mem : u ∈ moves R H k' F) :
    MoveOK N u := by
  rw [moves_eq] at mem
  induction k' generalizing F with
  | zero => contradiction
  | succ k ih =>
    rw [stream] at mem
    cases eq : selectMove R H F with
    | none => rw [eq] at mem;contradiction
    | some p =>
      rw [eq] at mem
      have dest := ((Within.refl F R).next eq).inside h r
      rcases List.mem_cons.mp mem with rfl|tail
      · obtain ⟨src,old,new⟩ := selected eq
        exact ⟨src.symm ▸ h,dest,r.ends _ new,h.ends _ old⟩
      · rw [advanceMove,eq] at tail
        exact ih dest tail

theorem Fast.transform (h : Fast src x (fun j => tree (a j)))
    (r : Fast src x (fun j => tree (b j))) (l : Fast src x (fun j => row (siteData (n j)) (cs j)))
    (cap : Bound src n) (s : Space src x) (ok : ∀ j, Inside (n j) (a j)) (hr : ∀ j, Inside (n j) (b j)) :
    Fast src x (fun j => row moveData (Closure.transform (a j) (b j) (cs j))) := by
  let count j := (a j).edges.length
  let tick j := RAM.advanceMove (b j) (cs j)
  let emitMove j := RAM.selectMove (b j) (cs j)
  let ix (u : Steps count) := u.1
  let current (u : Steps count) := advanceN (tick u.1) (a u.1) u.2.val
  have bound (u : Steps count) : Within (a u.1) (b u.1) (current u) := within_iter _ _ _ _
  have c : Counter src x count := ⟨h.snd.length,h.snd.len s⟩
  have pool := h.snd.append c.bound r.snd (r.snd.len s)
  obtain ⟨d,hp,small⟩ := pool.edgeRoom s
  have vs := Foot.nats (ns := fun u => (current u).vertices)
    (((h.fst.len s).pull ix).mono (fun u => Nat.le_of_eq (congrArg List.length (bound u).same)))
  have es := Foot.edges (es := fun u => (current u).edges) (hp.pull ix)
    ((c.bound.pull ix).mono (fun u => Nat.le_of_eq (bound u).len))
    (fun u e he => small _ _ ((bound u).sub he))
  have mem := (s.pull ix).extend (vs.pair es)
  have arg := Fast.id (fun u : Steps count => src u.1)
    (fun u => .pair (x u.1) (tree (current u)))
  have sel := arg.snd.selectMove (arg.fst.comp (r.pull ix)) (arg.fst.comp (l.pull ix))
    (cap.pull ix) mem (fun u => (bound u).inside (ok u.1) (hr u.1)) (fun u => hr u.1)
  have run := c.stream a tree moveData emitMove tick h (arg.snd.advanceMove sel mem) sel
  exact run.congr (by intro j;rw [Closure.transform,moves_eq])

end KMST.RAM
