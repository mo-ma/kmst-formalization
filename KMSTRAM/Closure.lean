import KMSTRAM.Local

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Metric
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {G : ι → Graph}
  {rs : ι → List Nat}

theorem Fast.bounds (h : Fast src x (fun i => graph (G i)))
    (storage : Space src x) (vertices : Bound src (fun i => (G i).n)) : GraphSize src G := by
  have edgeCount := h.snd.len storage
  refine ⟨vertices,edgeCount,?_⟩
  let es (i : ι) := (G i).oriented
  have vals := (h.oriented edgeCount).slots storage
  have price := (Fast.id (fun j : Slots es => src j.1)
    (fun j => .pair (x j.1) (edge (item es j)))).snd.snd.snd.price vals
  obtain ⟨p,hp,bound⟩ := price.size.num.add price.size.den
  refine ⟨fun i => p (bits (src i)),⟨p,hp,fun _ => Nat.le_refl _⟩,?_⟩
  intro i e he
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem he
  exact (fits_places _).mono (bound ⟨i,⟨k,hk⟩⟩)

theorem Fast.closure (graphRun : Fast src x (fun i => graph (G i))) (g : GraphSize src G)
    (region : Fast src x (fun i => row Data.atom (rs i))) (storage : Space src x) :
    Fast src x (fun i => graph (Metric.closure (G i) (rs i))) := by
  let vs (i : ι) := List.range (rs i).length
  let ix (j : Slots vs) := j.1
  let next (j : Slots vs) := vs j.1
  let env (j : Slots vs) := Data.pair (x j.1) (.atom (item vs j))
  let f (i : ι) (u : Nat) := (vs i).map (link (G i) (rs i) u)
  have len := region.len storage
  have list := region.length.range len
  have count : Bound src (fun i => (vs i).length) := len.mono (by simp [vs])
  have size : Bound (fun j : Slots vs => src j.1)
      (fun j => (f j.1 (item vs j)).length) := (count.pull ix).mono (by simp [f,ix])
  refine region.length.pair (list.flatMap count edge f size ?_)
  have arg := Fast.id (fun j : Slots vs => src j.1) env
  refine (arg.fst.comp (list.pull ix)).map (count.pull ix) edge
    (fun j => link (G j.1) (rs j.1) (item vs j)) ?_
  let owner (m : Slots next) := m.1.1
  have p := Fast.id (fun m : Slots next => src m.1.1)
    (fun m => .pair (env m.1) (.atom (item next m)))
  have reg := p.fst.fst.comp (region.pull owner)
  have zero := p.fst.fst.comp ((Fast.const src x 0).pull owner)
  have start := reg.getD p.fst.snd (len.pull owner) (a := fun _ => 0) zero
  have stop := reg.getD p.snd (len.pull owner) (a := fun _ => 0) zero
  have value := (p.fst.fst.comp (graphRun.pull owner)).distance (g.pull owner) start stop
  exact p.fst.snd.pair (p.snd.pair value.run)

namespace Instance

def localGraph (j : Job) := Metric.closure j.1.G (region j)

theorem local_graph : Fast Instance.src jobInput (fun j => graph (localGraph j)) :=
  jobGraph.closure jobSize jobRegion jobSpace

theorem local_size : GraphSize Instance.src localGraph :=
  local_graph.bounds jobSpace (jobRegion.len jobSpace)

end Instance
end KMST.RAM
