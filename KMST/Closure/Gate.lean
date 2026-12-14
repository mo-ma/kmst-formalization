import KMST.Closure.Chain

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Find the first edge from a connected set towards a destination.
The far side of the edge is connected, disjoint from the current set,
and contains the destination. The edge lies in every connected region
meeting the set and containing that destination. -/
namespace KMST.Closure
open Growth

variable {F : Tree} {G : Graph} {e : Edge} {a v y : Nat} {xs : List Nat} {P S : Mask}

def Ends (e : Edge) (a v : Nat) := (e.u = a ∧ e.v = v) ∨ (e.u = v ∧ e.v = a)

theorem Ends.both (h : Ends e a v) {A : Nat → Prop} (hu : A e.u) (hv : A e.v) :
    A a ∧ A v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hu,hv⟩
  · exact ⟨hv,hu⟩

theorem Ends.inside (h : Ends e a v) : internal S e = true ↔ S a = true ∧ S v = true := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [internal,and_comm]

theorem Ends.diff (h : Ends e a v) : P e.u ≠ P e.v ↔ P a ≠ P v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ne_comm]

theorem flood_agree {es : List Edge} (n : Nat) (start : ∀ w ∈ xs, P w = P y)
    (closed : ∀ e ∈ es, P e.u = P e.v) : ∀ w ∈ flood n es xs, P w = P y := by
  induction n generalizing xs es with
  | zero => exact start
  | succ n ih =>
    rw [flood]
    cases eq : es.find? (Metric.crosses xs) with
    | none => exact start
    | some e =>
      have same := closed e (List.mem_of_find?_eq_some eq)
      apply ih _ (fun a ha => closed _ (List.erase_subset ha))
      refine List.forall_mem_cons.mpr ⟨?_,start⟩
      by_cases hu : e.u ∈ xs
      · rw [Metric.orient,if_pos hu,← same]; exact start _ hu
      · have hv : e.v ∈ xs := by simpa [Metric.crosses,hu] using List.find?_some eq
        rw [Metric.orient,if_neg hu]; exact same.trans (start _ hv)

theorem inside_constant (tree : Unordered G F) (j : Joined F S)
    (closed : ∀ e ∈ F.edges, internal S e = true → P e.u = P e.v)
    (ha : a ∈ F.vertices) (hv : v ∈ F.vertices) (sa : S a = true) (sv : S v = true) :
    P a = P v := by
  have small := tree_of_joined tree j ha sa
  exact small.joined P (fun e he => closed _ (List.mem_filter.mp he).1 (List.mem_filter.mp he).2)
    _ (List.mem_filter.mpr ⟨ha,sa⟩) _ (List.mem_filter.mpr ⟨hv,sv⟩)

theorem Cut.joined (cut : Cut F e P) (tree : Unordered G F) (he : e ∈ F.edges) :
    Joined F P := by
  have pos : 0 < F.vertices.countP P ∧ 0 < F.vertices.countP (outside P) := by
    obtain ⟨u,v⟩ := tree.ends _ he
    have dif := cut.diff
    cases l : P e.u <;> cases r : P e.v
    · exact False.elim (dif (l.trans r.symm))
    · exact ⟨List.countP_pos_iff.mpr ⟨_,v,r⟩,List.countP_pos_iff.mpr ⟨_,u,by simp [outside,l]⟩⟩
    · exact ⟨List.countP_pos_iff.mpr ⟨_,u,l⟩,List.countP_pos_iff.mpr ⟨_,v,by simp [outside,r]⟩⟩
    · exact False.elim (dif (l.trans r.symm))
  have one : degree P F.edges = 1 := by
    have zero : degree P (F.edges.erase e) = 0 :=
      List.countP_eq_zero.mpr (by intro a ha; simp [cut.rest _ ha])
    unfold degree at *
    rw [(List.perm_cons_erase he).countP_eq _,List.countP_cons,zero,if_pos (decide_eq_true cut.diff)]
  have := tree.sparse _ pos.2
  have := split_edges P F.edges
  have sum : F.vertices.countP P + F.vertices.countP (outside P) = F.vertices.length :=
    split_counts _ _
  have := tree.count
  unfold Joined; omega

def far (F : Tree) (e : Edge) (v : Nat) : Mask := fun x => shore F e x == shore F e v

structure Gate (F : Tree) (xs : List Nat) (y : Nat) (e : Edge) (a v : Nat) : Prop where
  edge : e ∈ F.edges
  ends : Ends e a v
  old : a ∈ xs
  fresh : v ∉ xs
  toward : shore F e y = shore F e v

theorem Gate.cut (h : Gate F xs y e a v) (tree : Unordered G F) : Cut F e (far F e v) := by
  have cut := shore_cut tree h.edge
  constructor
  · apply h.ends.diff.mpr
    simp [far,h.ends.diff.mp cut.diff]
  · intro b hb; simp only [far,cut.rest _ hb]

theorem Gate.before (h : Gate F xs y e a v) (tree : Unordered G F)
    (sub : xs ⊆ F.vertices) (j : Joined F (mark xs)) :
    ∀ x ∈ xs, far F e v x = false := by
  intro x hx
  have cut := h.cut tree
  have eq : far F e v x = far F e v a := by
    apply inside_constant tree j _ (sub hx) (sub h.old) (mark_mem.mpr hx) (mark_mem.mpr h.old)
    intro b hb hit
    have neq : b ≠ e := by
      rintro rfl
      exact h.fresh (mark_mem.mp (h.ends.inside.mp hit).2)
    exact cut.rest b ((List.mem_erase_of_ne neq).mpr hb)
  rw [eq]
  simp [far,h.ends.diff.mp (shore_cut tree h.edge).diff]

theorem Gate.region (h : Gate F xs y e a v) (tree : Unordered G F)
    (sub : xs ⊆ F.vertices) (j : Joined F (mark xs)) (hy : y ∈ F.vertices)
    (reg : Joined F S) (sy : S y = true) {x : Nat} (hx : x ∈ xs) (sx : S x = true) :
    S a = true ∧ S v = true := by
  apply h.ends.inside.mp
  apply Classical.byContradiction
  intro no
  have same : far F e v x = far F e v y := by
    apply inside_constant tree reg _ (sub hx) hy sx sy
    intro b hb hit
    have ne : b ≠ e := by rintro rfl;exact no hit
    exact (h.cut tree).rest b ((List.mem_erase_of_ne ne).mpr hb)
  rw [h.before tree sub j x hx] at same
  simp [far,h.toward] at same

theorem gate_exists (tree : Unordered G F) (sub : xs ⊆ F.vertices) (ne : xs ≠ [])
    (hy : y ∈ F.vertices) (missing : y ∉ xs) : ∃ e a v, Gate F xs y e a v := by
  let es := F.edges.filter (internal (outside (mark xs)))
  let rs := flood es.length es [y]
  have closed (P : Mask) (all : ∀ e ∈ es, P e.u = P e.v) : ∀ w ∈ rs, P w = P y :=
    flood_agree _ (by simp) all
  have out : ∀ w ∈ rs, mark xs w = mark xs y := by
    apply closed
    intro e he
    have := (List.mem_filter.mp he).2
    simp [internal,outside] at this
    simp [this]
  have dis {w} (hw : w ∈ rs) (hit : w ∈ xs) : False := by
    have := out w hw
    simp [mark,hit,missing] at this
  obtain ⟨start,_,done⟩ := flood_spec (es := es) (xs := [y]) (Nat.le_refl _)
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil xs ne
  have dif : mark rs y ≠ mark rs r := fun eq =>
    dis (mark_mem.mp ((eq.symm).trans (mark_mem.mpr (start List.mem_cons_self)))) hr
  obtain ⟨e,he,hit⟩ := List.countP_pos_iff.mp (degree_pos tree hy (sub hr) dif)
  have cut : mark rs e.u ≠ mark rs e.v := of_decide_eq_true hit
  have ext {a v} (ends : Ends e a v) (_ha : a ∉ rs) (hv : v ∈ rs) : Gate F xs y e a v := by
    have miss : v ∉ xs := dis hv
    have mem : a ∈ xs := by
      apply Classical.byContradiction
      intro no
      have h : e ∈ es := List.mem_filter.mpr ⟨he,ends.inside.mpr
        ⟨by simp [mark,outside,no],by simp [mark,outside,miss]⟩⟩
      exact cut (done _ h)
    refine ⟨he,ends,mem,miss,?_⟩
    symm
    apply closed _ _ v hv
    intro f hf
    obtain ⟨edge,inside⟩ := List.mem_filter.mp hf
    have bad : f ≠ e := by
      rintro rfl
      have := (ends.inside.mp inside).1
      simp [outside,mark,mem] at this
    exact (shore_cut tree he).rest _ ((List.mem_erase_of_ne bad).mpr edge)
  by_cases u : e.u ∈ rs
  · have v : e.v ∉ rs := fun h => cut ((mark_mem.mpr u).trans (mark_mem.mpr h).symm)
    exact ⟨_,_,_,ext (Or.inr ⟨rfl,rfl⟩) v u⟩
  · have v : e.v ∈ rs := Classical.byContradiction (fun h => cut (by simp [mark,h,u]))
    exact ⟨_,_,_,ext (Or.inl ⟨rfl,rfl⟩) u v⟩

end KMST.Closure
