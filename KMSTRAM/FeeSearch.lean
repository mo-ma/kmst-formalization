import KMSTRAM.FeeLog

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {g : ι → Moving.Segment} {a : ι → Moving.Slot} {d : ι → Moving.Draft}
  {l : ι → List Moving.Slot} {arc : ι → Moving.Arc} {e : ι → Edge}
  {z w : ι → Rat} {b : ι → Search.Result}

open Moving (Segment Draft Slot)

namespace SegmentRun

theorem ask (r : SegmentRun src x g) (quota : Counter src x k)
    (valid : ∀ j, (g j).input.fixed ⊆ (g j).input.vertices) (sample : Fraction src x t) :
    Decides src x (fun j => (Moving.ask (g j) (k j) (First.size ((g j).atFee 0)) (t j)).1) := by
  have start := (r.atFee (.const _ _ 0)).size valid
  have size := (r.atFee sample).size valid
  exact (Decides.opposite quota.run start.run size.run).congr (by simp [Moving.ask])

theorem search (r : SegmentRun src x g) (quota : Counter src x k)
    (valid : ∀ j, (g j).input.fixed ⊆ (g j).input.vertices) :
    Fast src x (fun j => bracket (Moving.bracket (g j) (k j))) := by
  let count j := rounds (Moving.digitsFor (g j)) (g j).input.G.n
  let ix (m : Steps count) := m.1
  let q j := Moving.ask (g j) (k j) (First.size ((g j).atFee 0))
  have c := r.digits.rounds r.input.orderRun
  refine c.bisect r.space q ?_
  intro s mid
  have arg := Fast.id (fun m : Steps count => src m.1) (trialEnv x q)
  exact (r.change ix arg.fst s).ask ((quota.pull ix).comp arg.fst) (fun m => valid m.1) mid

theorem boundary (r : SegmentRun src x g) (br : Fast src x (fun j => bracket (b j))) :
    Fraction src x (fun j => (Moving.boundary (g j) (b j)).1) := by
  have hi := br.snd.price r.space
  exact br.intersect ((r.record hi).snd.rows hi r.space) r.space

theorem feeTree (r : SegmentRun src x g) (sample : Fraction src x t) (limit : Fraction src x z) :
    Fast src x (fun j => tree (Moving.tree (g j) (t j) (z j))) := by
  let arcs j := (Moving.record (g j) (t j)).out.taken
  let ix (m : Slots arcs) := m.1
  have list := (r.record sample).fst.snd
  have arg := Fast.id (fun m : Slots arcs => src m.1) (fun m => .pair (x m.1) (arcData (item arcs m)))
  have es := list.map (list.len r.space) edge (fun j a => a.eval (z j))
    (arg.snd.arcEval ((limit.pull ix).comp arg.fst) (list.slots r.space))
  exact r.input.vertices.pair es

theorem inside (g : Segment) (x z : Rat) : Inside g.input.G.n (Moving.tree g x z) := by
  have sub : (Moving.record g x).out.taken ⊆ Moving.arcs g :=
    (Roll.size g x _ (Nat.le_refl _)).inside
  refine ⟨fun _ hv => List.mem_range.mp hv,?_⟩
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (show e ∈
    (Moving.record g x).out.taken.map (fun a => a.eval z) from he)
  exact (g.atFee z).G.endpoints _ (by rw [Moving.arc_list];exact List.mem_map.mpr ⟨a,sub ha,rfl⟩)

theorem side (r : SegmentRun src x g) (valid : ∀ j, (g j).input.fixed ⊆ (g j).input.vertices)
    (sample : Fraction src x t) (limit : Fraction src x z) :
    Fast src x (fun j => row (gapData (g j).input.G.n) (Moving.side (g j) (t j) (z j))) := by
  have a := r.atFee limit
  have idle := (r.atFee sample).inactive
  have family := a.core.dappend idle r.space
  have b := r.feeTree sample limit
  have ok (j : ι) : ∀ v ∈ (g j).input.fixed, v < (g j).input.G.n :=
    fun _ hv => List.mem_range.mp (valid j hv)
  have l := b.removeList family a.fixed idle a.refined a.order r.space (fun _ => inside _ _ _) ok
  have h := b.removeList family a.fixed a.refined idle a.order r.space (fun _ => inside _ _ _) ok
  exact l.dappend h r.space

theorem route (r : SegmentRun src x g) (valid : ∀ j, (g j).input.fixed ⊆ (g j).input.vertices)
    (lo : Fraction src x t) (hi : Fraction src x w) (limit : Fraction src x z) :
    Fast src x (fun j => row (gapData (g j).input.G.n) (Moving.route (g j) (t j) (w j) (z j))) := by
  have l := r.side valid lo limit
  have a := r.atFee limit
  have m := a.middle (r.feeTree lo limit) (r.feeTree hi limit) (fun _ => inside _ _ _)
    (fun _ => inside _ _ _)
  exact (l.dappend m r.space).dappend (r.side valid hi limit) r.space

open Closure

theorem side_ok {g : Segment} {x z : Rat} {p : Gap} (valid : g.input.fixed ⊆ g.input.vertices)
    (mem : p ∈ Moving.side g x z) : GapOK g.input.G.n p := by
  have ok : ∀ v ∈ g.input.fixed, v < g.input.G.n := fun _ hv => List.mem_range.mp (valid hv)
  exact (List.mem_append.mp mem).elim (remove_ok (inside g x z) ok) (remove_ok (inside g x z) ok)

theorem route_ok {g : Segment} {x y z : Rat} {p : Gap} (valid : g.input.fixed ⊆ g.input.vertices)
    (mem : p ∈ Moving.route g x y z) : GapOK g.input.G.n p := by
  rcases List.mem_append.mp mem with left|right
  · rcases List.mem_append.mp left with side|mid
    · exact side_ok valid side
    obtain ⟨m,hm,hp⟩ := List.mem_flatMap.mp mid
    have ok := moves_ok (inside g x z) (inside g y z) hm
    exact (List.mem_append.mp hp).elim (endpoints_ok (a := g.atFee z) valid ok.left ok.add)
      (endpoints_ok (a := g.atFee z) valid ok.right ok.drop)
  · exact side_ok valid right

theorem solve (r : SegmentRun src x g) (quota : Counter src x k)
    (valid : ∀ j, (g j).input.fixed ⊆ (g j).input.vertices) :
    Fast src x (fun j => tree (Moving.pickTree (g j) (k j))) := by
  have br := r.search quota valid
  have list := r.route valid (br.fst.price r.space) (br.snd.price r.space) (r.boundary br)
  exact list.chooseGap r.input.order r.space quota (fun j _ mem => route_ok (valid j) mem)

end SegmentRun
end KMST.RAM
