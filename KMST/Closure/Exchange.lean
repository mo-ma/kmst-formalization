import KMST.Closure.Shore

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Fundamental exchanges preserving an entire laminar family.
Delete a source-only edge first. A crossing target edge exists inside
the smallest common node that contained both endpoints of this edge. -/
namespace KMST.Closure
open Growth

def replaceEdge (F : Tree) (f e : Edge) : Tree := ⟨F.vertices,e :: F.edges.erase f⟩

structure Exchange (F B : Tree) (f e : Edge) : Prop where
  vertices : F.vertices = B.vertices
  leaving : f ∈ F.edges
  entering : e ∈ B.edges
  common : (F.edges.erase f).Perm (B.edges.erase e)

variable {G : Graph} {F B R : Tree} {f e : Edge} {H : List Site} {S : Mask}

theorem Exchange.symm (a : Exchange F B f e) : Exchange B F e f :=
  ⟨a.vertices.symm,a.entering,a.leaving,a.common.symm⟩

theorem exchange_replace (F : Tree) (hf : f ∈ F.edges) (e : Edge) :
    Exchange F (replaceEdge F f e) f e :=
  ⟨rfl,hf,List.mem_cons_self,by simp [replaceEdge]⟩

theorem Exchange.joined (a : Exchange F B f e) (j : Joined F S)
    (pres : internal S f = true → internal S e = true) : Joined B S := by
  unfold Joined at *
  rw [a.vertices,(List.perm_cons_erase a.leaving).countP_eq _,List.countP_cons,
    a.common.countP_eq _] at j
  rw [(List.perm_cons_erase a.entering).countP_eq _,List.countP_cons]
  cases old : internal S f <;> cases new : internal S e <;> simp_all <;> omega

theorem Exchange.through (a : Exchange F B f e)
    (second : Unordered G B) (j : Joined F S) (hit : internal S e = true) :
    Joined B S ∧ internal S f = true := by
  refine ⟨a.joined j (fun _ => hit),?_⟩
  have pos : 0 < B.vertices.countP S :=
    List.countP_pos_iff.mpr ⟨_,(second.ends e a.entering).1,(Bool.and_eq_true_iff.mp hit).1⟩
  have cap := second.sparse _ pos
  unfold Joined at j
  rw [a.vertices,(List.perm_cons_erase a.leaving).countP_eq _,List.countP_cons,
    a.common.countP_eq _] at j
  rw [(List.perm_cons_erase a.entering).countP_eq _,List.countP_cons,hit] at cap
  cases old : internal S f <;> simp [old] at * <;> omega

theorem replace_tree (tree : Unordered G F) (hf : f ∈ F.edges)
    (input : e ∈ G.oriented) (hu : e.u ∈ F.vertices) (hv : e.v ∈ F.vertices)
    (dif : shore F f e.u ≠ shore F f e.v) : Unordered G (replaceEdge F f e) where
  distinct := tree.distinct
  valid := tree.valid
  input := List.cons_subset.mpr ⟨input,List.Subset.trans List.erase_subset tree.input⟩
  ends := List.forall_mem_cons.mpr ⟨⟨hu,hv⟩,fun a ha => tree.ends _ (List.erase_subset ha)⟩
  sparse := by
    intro S pos
    have cap := tree.sparse S pos
    change (e :: F.edges.erase f).countP (internal S) < F.vertices.countP S
    have eq := (List.perm_cons_erase hf).countP_eq (internal S)
    rw [List.countP_cons] at eq ⊢
    apply Nat.lt_of_not_ge
    intro bad
    have j : Joined F S := by unfold Joined; split at bad <;> split at eq <;> omega
    have hit : internal S e = true := by
      split at bad
      · assumption
      · split at eq <;> omega
    have found := (shore_cut tree hf).must tree j hu hv hit dif
    rw [found] at eq
    simp only [hit,if_true] at eq bad
    omega
  count := by
    change (e :: F.edges.erase f).length + 1 = F.vertices.length
    rw [List.length_cons,List.length_erase_of_mem hf]
    have := tree.count
    have := List.length_pos_of_mem hf
    omega

theorem containing (tree : Unordered G R) (fam : Family R H) (f : Edge) :
    ∃ S : Mask, Joined R S ∧ internal S f = true ∧
      ∀ c ∈ H, internal c.side f = true → Sub S c.side := by
  induction H with
  | nil =>
    refine ⟨fun _ => true,?_,rfl,by simp⟩
    change R.vertices.countP (fun _ => true) ≤ R.edges.countP (fun _ => true) + 1
    simp [tree.count]
  | cons c cs ih =>
    have sub : cs ⊆ c::cs := by simp
    obtain ⟨S,j,hit,least⟩ := ih ⟨fam.1.sublist sub,fun d hd => fam.2 d (sub hd)⟩
    by_cases smaller : internal c.side f = true ∧ ¬ Sub S c.side
    · refine ⟨c.side,fam.2 c List.mem_cons_self,smaller.1,?_⟩
      intro d hd inside
      rcases List.mem_cons.mp hd with hd|hd
      · subst d; exact Sub.refl _
      rcases fam.1 _ List.mem_cons_self _ (sub hd) with h|h|h
      · exact h
      · exact False.elim (smaller.2 ((least d hd inside).trans h))
      · exact False.elim (h _ (Bool.and_eq_true_iff.mp smaller.1).1
          (Bool.and_eq_true_iff.mp inside).1)
    · refine ⟨S,j,hit,List.forall_mem_cons.mpr ⟨?_,least⟩⟩
      intro hc
      exact Classical.byContradiction (fun no => smaller ⟨hc,no⟩)

def admissible (P : Mask) (H : List Site) (f e : Edge) : Bool :=
  decide (P e.u ≠ P e.v) && H.all (fun c => !(internal c.side f) || internal c.side e)

theorem admissible_iff {P : Mask} : admissible P H f e = true ↔
    P e.u ≠ P e.v ∧ ∀ c ∈ H, internal c.side f = true → internal c.side e = true := by
  simp [admissible,List.all_eq_true]
  grind

theorem exchange_exists (first : Unordered G F) (last : Unordered G R)
    (same : F.vertices = R.vertices) (fam : Family R H) (hf : f ∈ F.edges) :
    ∃ e ∈ R.edges, admissible (shore F f) H f e = true := by
  obtain ⟨S,j,hit,least⟩ := containing last fam f
  obtain ⟨hu,hv⟩ := first.ends _ hf
  rw [same] at hu hv
  obtain ⟨e,he,inside,dif⟩ := crossing_inside last j hu hv hit (shore_cut first hf).diff
  refine ⟨e,he,admissible_iff.mpr ⟨dif,?_⟩⟩
  intro c hc hf
  have sub := least _ hc hf
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp inside
  exact Bool.and_eq_true_iff.mpr ⟨sub _ a,sub _ b⟩

def protect (e : Edge) (Z : List Nat) := e.u :: e.v :: Z

variable {cs : List Site} {Z : List Nat} {t u : Tree}

theorem Exchange.cover (a : Exchange F B f e) (first : Unordered G F)
    (second : Unordered G B) (p : Pruning G cs (protect e Z) F t) :
    Closed B cs (protect f Z) t.vertices := by
  have hit : internal (mark t.vertices) e = true :=
    Bool.and_eq_true_iff.mpr ⟨mark_mem.mpr (p.keep List.mem_cons_self),
      mark_mem.mpr (p.keep (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  obtain ⟨j,through⟩ := a.through second (closed first p).joined hit
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp through
  refine ⟨j,List.cons_subset.mpr ⟨mark_mem.mp hu,List.cons_subset.mpr ⟨mark_mem.mp hv,?_⟩⟩,?_⟩
  · exact List.Subset.trans (by simp [protect] : Z ⊆ protect e Z) p.keep
  · rw [← a.vertices]
    exact p.omitted

theorem Exchange.align (a : Exchange F B f e) (first : Unordered G F)
    (second : Unordered G B) (left : Family F cs) (right : Family B cs)
    (valid : Z ⊆ F.vertices) :
    (close F cs (protect e Z)).vertices = (close B cs (protect f Z)).vertices := by
  obtain ⟨eu,ev⟩ := second.ends e a.entering
  obtain ⟨fu,fv⟩ := first.ends f a.leaving
  rw [← a.vertices] at eu ev
  have ve : protect e Z ⊆ F.vertices :=
    List.cons_subset.mpr ⟨eu,List.cons_subset.mpr ⟨ev,valid⟩⟩
  have vf : protect f Z ⊆ B.vertices := by
    rw [← a.vertices]
    exact List.cons_subset.mpr ⟨fu,List.cons_subset.mpr ⟨fv,valid⟩⟩
  have l := spec first ve (by simp [protect]) cs
  have r := spec second vf (by simp [protect]) cs
  have lr := least first l left (by simp [protect]) (a.symm.cover second first r)
  have rl := least second r right (by simp [protect]) (a.cover first second l)
  have eq : mark (close F cs (protect e Z)).vertices = mark (close B cs (protect f Z)).vertices := by
    funext v
    rw [Bool.eq_iff_iff,mark_mem,mark_mem]
    exact ⟨fun h => lr h,fun h => rl h⟩
  have x := congrArg Tree.vertices (marked_tree first l.tree l.vertices l.edges).2
  have y := congrArg Tree.vertices (marked_tree second r.tree r.vertices r.edges).2
  simp only [restrict] at x y
  rw [eq,a.vertices] at x
  exact x.symm.trans y

theorem sub_perm (first : Unordered G F) (last : Unordered G R)
    (same : F.vertices = R.vertices) (sub : F.edges ⊆ R.edges) : F.edges.Perm R.edges := by
  have unique (t : Tree) (h : Unordered G t) {e : Edge} (mem : e ∈ t.edges) :
      t.edges.count e = 1 := by
    have cut := shore_cut h mem
    have no : e ∉ t.edges.erase e := fun he => cut.diff (cut.rest _ he)
    rw [(List.perm_cons_erase mem).count_eq _,List.count_cons_self,List.count_eq_zero_of_not_mem no]
  apply List.perm_iff_count.mpr
  intro e
  by_cases hf : e ∈ F.edges
  · rw [unique F first hf,unique R last (sub hf)]
  have no : e ∉ R.edges := by
    intro he
    have cut := shore_cut last he
    obtain ⟨hu,hv⟩ := last.ends e he
    rw [← same] at hu hv
    apply cut.diff
    apply first.joined _ _ _ hu _ hv
    intro f h
    have ne : f ≠ e := fun eq => hf (eq ▸ h)
    exact cut.rest _ ((List.mem_erase_of_ne ne).mpr (sub h))
  rw [List.count_eq_zero_of_not_mem hf,List.count_eq_zero_of_not_mem no]

theorem close_perm (first : Unordered G F) (last : Unordered G R)
    (same : F.vertices = R.vertices) (perm : F.edges.Perm R.edges)
    (left : Family F cs) (right : Family R cs) (valid : Z ⊆ F.vertices) (ne : Z ≠ []) :
    (close F cs Z).vertices.length = (close R cs Z).vertices.length := by
  have l := spec first valid ne cs
  have r := spec last (same ▸ valid : Z ⊆ R.vertices) ne cs
  have transfer (xs : List Nat) : Closed F cs Z xs ↔ Closed R cs Z xs := by
    have join : Joined F (mark xs) ↔ Joined R (mark xs) := by
      unfold Joined; rw [same,perm.countP_eq _]
    exact ⟨fun h => ⟨join.mp h.joined,h.keep,by rw [← same];exact h.omitted⟩,
      fun h => ⟨join.mpr h.joined,h.keep,by rw [same];exact h.omitted⟩⟩
  apply Nat.le_antisymm
  · exact length_subset l.tree.distinct
      (least first l left ne ((transfer _).mpr (closed last r)))
  · exact length_subset r.tree.distinct
      (least last r right ne ((transfer _).mp (closed first l)))

end KMST.Closure
