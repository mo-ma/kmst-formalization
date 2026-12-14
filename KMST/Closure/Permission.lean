import KMST.Closure.Least

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Comparing two prunings with different permissions or requirements.
One removed permission can be simulated by an explicit first hit. -/
namespace KMST.Closure
open Growth

variable {G : Graph} {F t u : Tree} {cs ds : List Site} {Z W : List Nat}

theorem mono (tree : Unordered G F) (a : Pruning G cs Z F t) (fam : Family F cs)
    (ne : Z ≠ []) (b : Pruning G ds W F u) (less : ds ⊆ cs) (more : Z ⊆ W) :
    t.vertices ⊆ u.vertices := by
  apply least tree a fam ne
  refine ⟨(closed tree b).joined,List.Subset.trans more b.keep,?_⟩
  intro v hv miss
  obtain ⟨d,hd,hit,away⟩ := b.omitted _ hv miss
  exact ⟨_,less hd,hit,away⟩

theorem induced_eq (tree : Unordered G F) (a : Pruning G cs Z F t)
    (b : Pruning G ds W F u) (tu : t.vertices ⊆ u.vertices) (ut : u.vertices ⊆ t.vertices) :
    t = u := by
  have eq : mark t.vertices = mark u.vertices := by
    funext v
    rw [Bool.eq_iff_iff,mark_mem,mark_mem]
    exact ⟨fun h => tu h,fun h => ut h⟩
  exact (marked_tree tree a.tree a.vertices a.edges).2.symm.trans
    ((congrArg (restrict F) eq).trans (marked_tree tree b.tree b.vertices b.edges).2)

theorem independent (tree : Unordered G F) (a : Pruning G cs Z F t)
    (fam : Family F cs) (ne : Z ≠ []) (b : Pruning G ds Z F u)
    (same : ∀ c, c ∈ cs ↔ c ∈ ds) : t = u := by
  have sub : ds ⊆ cs := fun c h => (same c).mpr h
  have rev : cs ⊆ ds := fun c h => (same c).mp h
  have fam' : Family F ds := ⟨fam.1.sublist sub,fun d hd => fam.2 d (sub hd)⟩
  exact induced_eq tree a b (mono tree a fam ne b sub (List.Subset.refl _))
    (mono tree b fam' ne a rev (List.Subset.refl _))

def close (F : Tree) (cs : List Site) (Z : List Nat) : Tree :=
  (peel cs Z F.vertices.length F).1

theorem spec (tree : Unordered G F) (valid : Z ⊆ F.vertices) (ne : Z ≠ []) (cs : List Site) :
    Pruning G cs Z F (close F cs Z) :=
  (peel_spec _ tree valid (Nat.le_refl _) ne).1

theorem order_independent (tree : Unordered G F) (fam : Family F cs)
    (valid : Z ⊆ F.vertices) (ne : Z ≠ []) (same : ∀ c, c ∈ cs ↔ c ∈ ds) :
    close F cs Z = close F ds Z :=
  independent tree (spec tree valid ne _) fam ne (spec tree valid ne _) same

theorem sampled (i : Input) : close (raw i) (inactive i) i.fixed = pruned i := by
  simp [close,raw,Input.vertices,pruned,prune]

def requireHit (c : Site) (u : Tree) (Z : List Nat) : List Nat :=
  match u.vertices.find? c.side with
  | none => Z
  | some v => v :: Z

theorem permission (tree : Unordered G F) {c : Site} (fam : Family F (c::cs))
    (valid : Z ⊆ F.vertices) (ne : Z ≠ []) :
    close F (c::cs) (requireHit c (close F cs Z) Z) = close F cs Z := by
  let u := close F cs Z
  let W := requireHit c u Z
  have b : Pruning G cs Z F u := spec tree valid ne _
  have sub : cs ⊆ c::cs := by simp
  have fam' : Family F cs := ⟨fam.1.sublist sub,fun d hd => fam.2 _ (sub hd)⟩
  have both : Z ⊆ W ∧ W ⊆ u.vertices := by
    unfold W requireHit
    cases eq : u.vertices.find? c.side with
    | none => exact ⟨List.Subset.refl _,b.keep⟩
    | some v => exact ⟨by simp,List.cons_subset.mpr ⟨List.mem_of_find?_eq_some eq,b.keep⟩⟩
  have non : W ≠ [] := by
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil Z ne
    exact List.ne_nil_of_mem (both.1 hr)
  let t := close F (c::cs) W
  have a : Pruning G (c::cs) W F t :=
    spec tree (List.Subset.trans both.2 b.vertices.subset) non _
  have tu : t.vertices ⊆ u.vertices := by
    apply least tree a fam non
    refine ⟨(closed tree b).joined,both.2,?_⟩
    intro v hv no
    obtain ⟨d,hd,hit,away⟩ := b.omitted _ hv no
    exact ⟨_,sub hd,hit,away⟩
  apply induced_eq tree a b tu
  apply least tree b fam' ne
  refine ⟨(closed tree a).joined,List.Subset.trans both.1 a.keep,?_⟩
  intro v hv miss
  obtain ⟨d,hd,yes,away⟩ := a.omitted _ hv miss
  rcases List.mem_cons.mp hd with hd|hd
  · subst d
    have no : v ∉ u.vertices := by
      intro mem
      cases eq : u.vertices.find? c.side with
      | none => exact List.find?_eq_none.mp eq v mem yes
      | some w =>
        have hw : w ∈ W := by simp [W,requireHit,eq]
        exact Bool.noConfusion ((away w (a.keep hw)).symm.trans (List.find?_some eq))
    obtain ⟨e,he,hit,dis⟩ := b.omitted _ hv no
    exact ⟨_,he,hit,fun x hx => dis _ (tu hx)⟩
  · exact ⟨_,hd,yes,away⟩

end KMST.Closure
