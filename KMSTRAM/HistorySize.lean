import KMSTRAM.Prefix

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {n m : ι → Nat}
  {i : ι → Input} {p : ι → Form} {h : ι → Param.History} {t : ι → Rat}

theorem Foot.form (cap : Bound src m) (small : ∀ j, FormSmall (m j) (p j)) :
    Foot src (fun j => RAM.form (p j)) :=
  (Foot.price (f := fun j => (p j).base) (Precision.of_small cap (fun j => (small j).1))).pair
    (Foot.price (f := fun j => (p j).slope) (Precision.of_small cap (fun j => (small j).2)))

theorem Foot.labels (cap : Bound src n) (c : ι → Nat → Nat) :
    Foot src (fun j => RAM.labels (n j) (c j)) :=
  Foot.nats (ns := fun j => (List.range (n j)).map (c j)) (cap.mono (by simp))

theorem Foot.site (cap : Bound src n) (u : ι → Site) :
    Foot src (fun j => siteData (n j) (u j)) :=
  (Foot.atom src (fun j => (u j).owner)).pair
    (Foot.nats (ns := fun j => side (n j) (u j)) (cap.mono
      (fun _ => Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range))))

theorem Foot.recorded {es : ι → List Edge} {G : ι → Graph} (g : GraphSize src G)
    (len : Bound src (fun j => (es j).length)) (inside : ∀ j, es j ⊆ (G j).edges) :
    Foot src (fun j => row edge (es j)) := by
  obtain ⟨d,hp,le⟩ := g.prices
  let ix (j : Slots es) := j.1
  have prec : Precision (fun j : Slots es => src j.1) (fun j => (item es j).weight) :=
    Precision.of_small (hp.pull ix) (fun j => le j.1 _ (List.mem_append_left _
      (inside j.1 (item_mem es j))))
  exact Foot.list (e := edge) len ((Foot.atom _ _).pair ((Foot.atom _ _).pair (Foot.price prec)))

theorem Foot.history (g : GraphSize src (fun j => (i j).G)) (steps : Bound src n)
    (cap : Bound src m) (sizes : ∀ j, HistorySize (i j) (n j) (m j) (h j)) :
    Foot src (fun j => RAM.history (i j).G.n (h j)) := by
  let ts j := (h j).trace
  let ps j := (h j).phases
  have cs : Bound src (fun j => (ts j).length) :=
    (steps.mul g.vertices).mono (fun j => (sizes j).charges)
  have ds : Bound src (fun j => (ps j).length) := steps.mono (fun j => (sizes j).count)
  have trace : Foot src (fun j => row (charge (i j).G.n) (ts j)) := by
    let ix (l : Slots ts) := l.1
    refine Foot.dlist (e := fun j => charge (i j).G.n) cs ?_
    exact (Foot.site (g.vertices.pull ix) (fun l => (item ts l).1)).pair
      (Foot.form (p := fun l => (item ts l).2) (cap.pull ix)
        (fun l => (sizes l.1).times _ (item_mem ts l)))
  have phases : Foot src (fun j => row (interval (i j).G.n) (ps j)) := by
    let ix (l : Slots ps) := l.1
    have bounded (l : Slots ps) := (sizes l.1).phases _ (item_mem ps l)
    have leaders := Foot.nats (ns := fun l => (item ps l).leaders)
      ((g.vertices.pull ix).mono (fun l => (bounded l).1))
    have duration := Foot.form (p := fun l => (item ps l).duration)
      (cap.pull ix) (fun l => (bounded l).2)
    exact Foot.dlist (e := fun j => interval (i j).G.n) ds
      ((Foot.labels (g.vertices.pull ix) (fun l => (item ps l).label)).pair
        (leaders.pair duration))
  have edges := Foot.recorded (es := fun j => (h j).recorded) g
    (steps.mono (fun j => (sizes j).recorded)) (fun j => (sizes j).inside)
  exact (Foot.labels g.vertices (fun j => (h j).color)).pair
    (trace.pair (edges.pair phases))

end KMST.RAM
