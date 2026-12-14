import KMST.Moving.Layers

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Moving
open Growth Closure Param Search Bridge
variable {g : Segment} {x y z : Rat}

def side (g : Segment) (x z : Rat) :=
  let j := g.atFee x
  let i := g.atFee z
  removeList (tree g x z) (family i j) i.fixed (inactive j) (refined i) ++
    removeList (tree g x z) (family i j) i.fixed (refined i) (inactive j)

def route (g : Segment) (x y z : Rat) :=
  (side g x z ++ middle (g.atFee z) (tree g x z) (tree g y z)) ++ side g y z

theorem commonPerm (lim : Limit g x z) (conn : Connected g.input.G) :
    Permitted (g.atFee z) (core (g.atFee z)) (refined (g.atFee z)) :=
  ⟨refined_core _,fun _ h => refined_paid h,_,_,
    layers lim conn (Or.inr (List.Subset.refl _)),lim.equal conn⟩

theorem side_spec (lim : Limit g x z) (conn : Connected g.input.G) (valid : g.input.fixed ⊆ g.input.vertices) :
    let j := g.atFee x
    let u := g.atFee z
    Route u (pruned j).vertices.length (size (tree g x z) (refined u) u.fixed) (side g x z) := by
  intro j u
  have base := sampleBase lim conn valid
  have old : inactive j ⊆ family u j := by simp [family]
  have new : refined u ⊆ family u j := fun _ h => List.mem_append_left _ (refined_core u h)
  have orig (A : List Site) (ha : A ⊆ refined u) : Permitted u (family u j) (A ++ inactive j) := by
    refine ⟨List.append_subset.mpr ⟨List.Subset.trans ha new,old⟩,?_,_,_,
      layers lim conn (Or.inl (by simp [j])),lim.equal conn⟩
    intro d hd
    rcases List.mem_append.mp hd with mem|mem
    · exact refined_paid (ha mem)
    · exact limiting_funded lim conn mem
  have shared (A : List Site) (ha : A ⊆ inactive j) : Permitted u (family u j) (A ++ refined u) := by
    refine ⟨List.append_subset.mpr ⟨List.Subset.trans ha old,new⟩,?_,_,_,
      layers lim conn (Or.inr (by simp [u])),lim.equal conn⟩
    intro d hd
    rcases List.mem_append.mp hd with mem|mem
    · exact limiting_funded lim conn (ha mem)
    · exact refined_paid mem
  have left := (base.changes orig).symm
  have right := base.changes shared
  have eq : close (tree g x z) (refined u ++ inactive j) u.fixed =
      close (tree g x z) (inactive j ++ refined u) u.fixed :=
    order_independent base.tree (base.perms (orig _ (List.Subset.refl _))) base.keep
      (by simp [Input.fixed]) (fun d => by simp [or_comm])
  rw [← sampled j,← lim.shape.closed]
  exact (left.end_eq (congrArg (fun t => t.vertices.length) eq)).append right

theorem route_spec (left : Limit g x z) (right : Limit g y z)
    (conn : Connected g.input.G) (valid : g.input.fixed ⊆ g.input.vertices) :
    let u := g.atFee z
    let j := g.atFee x
    let l := g.atFee y
    Route u (pruned j).vertices.length (pruned l).vertices.length (route g x y z) := by
  have a := core_base (sampleBase left conn valid)
  have b := core_base (sampleBase right conn valid)
  have path := (transform_spec a.tree b.tree rfl a.fam b.fam).1
  have steps := chain_route a b (commonPerm left conn) path
  exact ((side_spec left conn valid).append steps).append (side_spec right conn valid).symm

theorem side_count (g : Segment) (x z : Rat) : (side g x z).length ≤
    (core (g.atFee z)).length + 2 * g.input.G.n ^ 2 := by
  let i := g.atFee z
  let j := g.atFee x
  have a := remove_length (tree g x z) (family i j) i.fixed (inactive j) (refined i)
  have b := remove_length (tree g x z) (family i j) i.fixed (refined i) (inactive j)
  have le : (refined i).length ≤ (core i).length := List.length_filter_le _ _
  have h : (inactive j).length ≤ 2 * g.input.G.n ^ 2 := inactive_count j
  rw [side,List.length_append]
  exact Nat.le_trans (Nat.add_le_add a b) (Nat.add_le_add le h)

theorem route_count (left : Limit g x z) (right : Limit g y z)
    (conn : Connected g.input.G) (valid : g.input.fixed ⊆ g.input.vertices) :
    (route g x y z).length ≤ 8 * g.input.G.n ^ 2 + 6 * g.input.G.n := by
  let u := g.atFee z
  let j := g.atFee x
  let l := g.atFee y
  have a := core_base (sampleBase left conn valid)
  have b := core_base (sampleBase right conn valid)
  have len : (transform (tree g x z) (tree g y z) (core u)).length + 1 ≤ g.input.G.n := by
    have h := (transform_spec a.tree b.tree rfl a.fam b.fam).2
    have v : (tree g x z).vertices.length = g.input.G.n := List.length_range
    rw [← v];exact h
  have four (ms : List Move) : (ms.flatMap (across u (core u) (refined u))).length = 4*ms.length := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 4 + _ = _
      omega
  have lx : (side g x z).length ≤ (core u).length + 2 * g.input.G.n ^ 2 := side_count g x z
  have ly : (side g y z).length ≤ (core u).length + 2 * g.input.G.n ^ 2 := side_count g y z
  have coreSize : (core u).length ≤ 1 + g.input.G.n + 2 * g.input.G.n ^ 2 := core_count u
  unfold u at four len lx ly coreSize
  rw [route,List.length_append,List.length_append,middle,four]
  omega

end KMST.Moving
