import KMSTRAM.Pile

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth PrizeFlow Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {s u₁ : ι → Cash} {d : ι → Rat} {us vs : ι → List Nat} {v : ι → Nat}
  {E : ι → PrizeFlow.Set} {a : ι → Budget} {b : ι → Band} {bs : ι → List Band}
  {r : ι → Row} {rs : ι → List (Support.Weight Row)} {f : ι → PrizeFlow.Frame}
  {o : ι → Offer} {es : ι → List Edge} {e : ι → Edge}
  {z : ι → Alarm} {pop : ι → Population} {st : ι → PrizeFlow.State Population}

theorem Problem.permissions (h : Problem src x i)
    (data : Fast src x (fun j => popData (i j).G.n (pop j))) :
    Fast src x (fun j => row (siteData (i j).G.n) (PrizeFlow.permissions (i j) (pop j))) := by
  let bands j := (pop j).bands
  have list := data.fst.fst
  have sub : Bank (fun m : Slots bands => src m.1)
      (fun m => .pair (x m.1) (bandData (i m.1).G.n (item bands m)))
      (fun m => i m.1) (fun m => (item bands m).part) :=
    ⟨h.each list,(Fast.id _ _).snd.snd⟩
  exact list.dflatMap h.space (fun j => siteData (i j).G.n)
    (fun j b => PrizeFlow.idle (i j) b.part) sub.idle

theorem Problem.trim (h : Problem src x i)
    (data : Fast src x (fun j => popData (i j).G.n (pop j)))
    (ok : ∀ j, PrizeFlow.Within (i j) (PrizeFlow.pile (pop j))) :
    Fast src x (fun j => tree (PrizeFlow.trim (i j) (pop j))) := by
  have scan := h.scanPile (data.pile h.space) ok
  have frame : Fast src x (fun j => tree (PrizeFlow.frameTree (i j) (pop j))) :=
    h.vertices.pair scan.snd
  have inside (j : ι) : Inside (i j).G.n (PrizeFlow.frameTree (i j) (pop j)) := by
    refine ⟨fun _ hv => List.mem_range.mp hv,?_⟩
    intro e he
    have ends := ok j e ((PrizeFlow.scan_spec (ok j)).sub he)
    exact ⟨List.mem_range.mp (ends List.mem_cons_self),
      List.mem_range.mp (ends (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  exact frame.peel (h.permissions data) h.node.one h.orderRun h.space inside
    (by intro j v hv;rw [List.mem_singleton.mp hv];exact (i j).validRoot)

theorem Problem.bundle (h : Problem src x i)
    (data : Fast src x (fun j => popData (i j).G.n (pop j)))
    (ok : ∀ j, PrizeFlow.Within (i j) (PrizeFlow.pile (pop j))) :
    Fast src x (fun j => row edge (PrizeFlow.bundle (i j) (pop j))) := by
  have tr := h.trim data ok
  let es j := (PrizeFlow.trim (i j) (pop j)).edges
  let ds j := (pop j).deals
  have net := h.data.fst.oriented (h.data.fst.snd.len h.space)
  have first := tr.snd.dfilter h.space (fun j e => decide (e ∈ (i j).G.oriented)) (by
    let ix (m : Slots es) := m.1
    have arg := Fast.id (fun m : Slots es => src m.1) (fun m => .pair (x m.1) (edge (item es m)))
    exact (Decides.memEdge arg.snd (arg.fst.comp (net.pull ix)) (tr.snd.slots h.space)).congr
      (by simp [ix,es]))
  have remaining := data.snd.snd.dfilter h.space
    (fun j o => decide (o.endpoints.seed ∈ (PrizeFlow.trim (i j) (pop j)).vertices)) (by
      let ix (m : Slots ds) := m.1
      have arg := Fast.id (fun m : Slots ds => src m.1) (fun m => .pair (x m.1) (dealData (item ds m)))
      exact (Decides.mem arg.snd.fst.fst (arg.fst.comp (tr.fst.pull ix))
        ((tr.fst.len h.space).pull ix)).congr (by simp [ix,ds]))
  have paths := remaining.dflatMap h.space (fun _ => edge) (fun _ o => o.path.edges)
    (by exact (Fast.id _ _).snd.snd.snd)
  exact first.dappend paths h.space

theorem Problem.output (h : Problem src x i)
    (data : Fast src x (fun j => popData (i j).G.n (pop j)))
    (ok : ∀ j, PrizeFlow.Within (i j) (PrizeFlow.pile (pop j))) :
    Fast src x (fun j => tree (PrizeFlow.output (i j) (pop j))) :=
  (h.bundle data ok).connect h.space h.node

namespace Instance

theorem prizeRun : PrizeRun :=
  job.output (pop := fun j => (PrizeFlow.execute (request j) policy).1.data)
    execution.snd (fun j => (PrizeFlow.execution_record (req_input.oracle j)).valid)

end Instance

theorem solver_realized : Realized := Instance.from_prize Instance.prizeRun

end KMST.RAM
