import KMST.Growth.Prune

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A nonempty intersection of two subtrees has the tree edge count.
We prove this by counting the union in the ambient forest. It applies
to every component at every stage of the growth run. -/
namespace KMST.Growth
variable [funding : Funding]

def Joined (t : Tree) (S : Nat → Bool) :=
  t.vertices.countP S ≤ t.edges.countP (internal S) + 1

variable {G : Graph} {t F : Tree} {i : Input} {s : State} {S : Nat → Bool}

theorem count_mono {α : Type} {p q : α → Bool} {l : List α}
    (imp : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp imp
    have := ih tail
    rw [List.countP_cons,List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem intersection (ambient : Unordered G F) (tree : Unordered G t)
    (hv : t.vertices.Sublist F.vertices) (he : t.edges.Sublist F.edges)
    (join : Joined F S) : Joined t S := by
  obtain ⟨us,p⟩ := hv.exists_perm_append
  obtain ⟨es,q⟩ := he.exists_perm_append
  let U : Nat → Bool := fun v => decide (v ∈ t.vertices) || S v
  have dis := (List.nodup_append.mp (p.nodup_iff.mp ambient.distinct)).2.2
  have inside : ∀ v ∈ t.vertices, U v = true := by intro v hm; simp [U,hm]
  have left := List.countP_eq_length.mpr inside
  have right : us.countP U = us.countP S := by
    apply List.countP_congr
    intro v h
    have out : v ∉ t.vertices := fun hv => dis v hv v h rfl
    simp [U,out]
  have all : t.edges.countP (internal U) = t.edges.length := by
    apply List.countP_eq_length.mpr
    intro e h
    obtain ⟨a,b⟩ := tree.ends e h
    simp [internal,inside _ a,inside _ b]
  have le : es.countP (internal S) ≤ es.countP (internal U) := by
    apply count_mono
    intro e _ yes
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
    simp [internal,U,a,b]
  have verts : F.vertices.countP U = t.vertices.length + us.countP S := by
    rw [p.countP_eq U,List.countP_append,left,right]
  have count := tree.count
  have pos : 0 < F.vertices.countP U := by omega
  have bound := ambient.sparse _ pos
  rw [verts,q.countP_eq _,List.countP_append,all] at bound
  unfold Joined at *
  rw [p.countP_eq _,q.countP_eq _,List.countP_append,List.countP_append] at join
  omega

theorem joined_of_span {r : Nat} (hr : r < G.n)
    (sub : t.edges ⊆ G.oriented) (nd : t.vertices.Nodup)
    (span : Metric.Spans [r] (t.edges.filter (internal S)) (t.vertices.filter S)) :
    Joined t S := by
  unfold Joined
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  by_cases pos : 0 < (t.vertices.filter S).length
  · have input : t.edges.filter (internal S) ⊆ G.oriented :=
      fun _ h => sub (List.mem_filter.mp h).1
    obtain ⟨ft,rest,perm⟩ := Metric.extract_spec pos hr input span
      (nd.sublist List.filter_sublist) (Nat.le_refl _)
    have len := (perm Rat Edge.weight (fun _ => rfl)).length_eq
    simp only [List.length_map,List.length_append] at len
    have := ft.quota
    have := ft.tree.count
    omega
  · omega

theorem cluster_joined (ok : Invariant i s) (sub : s.recorded ⊆ (run i).recorded)
    (a : Nat) : Joined (raw i) (fun v => s.color v == a) := by
  let P := fun v => s.color v == a
  by_cases hit : 0 < i.vertices.countP P
  · obtain ⟨r,hr,yes⟩ := List.countP_pos_iff.mp hit
    have eq : s.color r = a := eq_of_beq yes
    apply joined_of_span (List.mem_range.mp hr : r < i.G.n) (records_inside i) List.nodup_range
    intro f start closed v hv
    have ev : s.color v = a := eq_of_beq (List.mem_filter.mp hv).2
    let g := fun u => if s.color u = a then f u else false
    have agree : ∀ e ∈ s.recorded, g e.u = g e.v := by
      intro e he
      have same := (ok.tight _ he).2.1
      by_cases h : s.color e.v = a
      · have member : e ∈ (raw i).edges.filter (internal P) :=
          List.mem_filter.mpr ⟨sub he,by simp [internal,P,same,h]⟩
        simp only [g,same,h,if_true,closed e member]
      · simp [g,same,h]
    have same := ok.closure g agree v r (ev.trans eq.symm)
    simpa [g,ev,eq,start _ List.mem_cons_self] using same
  · have z : (raw i).vertices.countP (fun v => s.color v == a) = 0 :=
      Nat.eq_zero_of_not_pos hit
    unfold Joined
    rw [z]; exact Nat.zero_le _

theorem records_mono (i : Input) (s : State) (n : Nat) :
    s.recorded ⊆ (iterate i n s).recorded := by
  induction n generalizing s with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    rw [iterate]
    cases ev : next i s with
    | none => exact List.Subset.refl _
    | some b =>
      apply List.Subset.trans _ (ih (step i s b))
      simp only [step]
      cases b.item <;> simp

theorem phase_joined {p : Phase} (hp : p ∈ (run i).phases) (a : Nat) :
    Joined (raw i) (fun v => p.label v == a) := by
  have loop (n : Nat) (s : State) (ok : Invariant i s)
      (fin : iterate i n s = run i)
      (hist : ∀ p ∈ s.phases, Joined (raw i) (fun v => p.label v == a)) :
      ∀ p ∈ (iterate i n s).phases, Joined (raw i) (fun v => p.label v == a) := by
    induction n generalizing s with
    | zero => exact hist
    | succ n ih =>
      have sub : s.recorded ⊆ (run i).recorded := by rw [← fin]; exact records_mono _ _ _
      rw [iterate] at fin ⊢
      cases ev : next i s with
      | none => exact hist
      | some b =>
        rw [ev] at fin
        apply ih _ (ok.stepInv ev) fin
        exact List.forall_mem_cons.mpr ⟨cluster_joined ok sub a,hist⟩
  exact loop _ initial (inv_start i) rfl (by simp [initial]) p hp

theorem pruned_joined (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    {p : Phase} (hp : p ∈ (run i).phases) (a : Nat) :
    Joined (pruned i) (fun v => p.label v == a) := by
  have ok := (prune_spec conn valid).1
  exact intersection (raw_tree conn) ok.tree ok.vertices ok.edges (phase_joined hp a)

end KMST.Growth
