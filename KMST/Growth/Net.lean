import KMST.Growth.Fork

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Cover a tree by a bounded number of centers. Instead of choosing
a maximal separated set, walk the tree twice and place a center whenever
the previous center is too far away. Only analysis uses this walk. -/
namespace KMST.Growth

structure Distances (G : Graph) where
  dist : Nat → Nat → Rat
  self : ∀ v, dist v v = 0
  nonneg : ∀ u v, 0 ≤ dist u v
  step : ∀ e ∈ G.oriented, ∀ x, dist e.v x ≤ e.weight + dist e.u x

variable {G : Graph} {v : Nat} {vs : List Nat} {es : List Edge} {tol : Rat}

def Near (D : Distances G) (tol : Rat) (centers : List Nat) (v : Nat) : Prop :=
  ∃ c ∈ centers, D.dist v c ≤ tol

theorem Near.more {D : Distances G} {A B : List Nat}
    (h : Near D tol A v) (inc : A ⊆ B) : Near D tol B v := by
  obtain ⟨c,hc,le⟩ := h
  exact ⟨c,inc hc,le⟩

theorem Fork.walk (tree : Fork v vs es) (D : Distances G) (ht : 0 ≤ tol)
    (edges : es ⊆ G.oriented) (start : Nat) :
    ∃ cs : List Nat, cs ⊆ vs ∧ (∀ w ∈ vs, Near D tol (start :: cs) w) ∧
      ∃ last ∈ start :: cs, (cs.length : Rat)*tol + D.dist v last ≤
        D.dist v start + 2 * total Edge.weight es := by
  induction tree generalizing start with
  | leaf w =>
    by_cases h : D.dist w start ≤ tol
    · refine ⟨[],by simp,?_,start,List.mem_cons_self,?_⟩
      · intro x hx
        have eq : x = w := by simpa using hx
        exact ⟨start,List.mem_cons_self,eq.symm ▸ h⟩
      · simp only [List.length_nil,total]; grind
    · refine ⟨[w],List.Subset.refl _,?_,w,by simp,?_⟩
      · intro x hx
        have eq : x = w := by simpa using hx
        subst x
        exact ⟨w,by simp,by rw [D.self]; exact ht⟩
      · simp only [List.length_cons,List.length_nil,total,D.self]; grind
  | @join l r ls rs e _ _ left right =>
    have he := edges List.mem_cons_self
    have lsIn : ls ⊆ G.oriented := fun _ h =>
      edges (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    have rsIn : rs ⊆ G.oriented := fun _ h =>
      edges (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    obtain ⟨cs,hc,cl,m,hm,bl⟩ := left lsIn start
    obtain ⟨ds,hd,cr,z,hz,br⟩ := right rsIn m
    have inc : start :: cs ⊆ start :: (cs ++ ds) := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ ha)
    have inc' : m :: ds ⊆ start :: (cs ++ ds) := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact inc hm
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ ha)
    refine ⟨cs ++ ds,?_,?_,z,inc' hz,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ (hc ha)
      · exact List.mem_append_right _ (hd ha)
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact (cl a ha).more inc
      · exact (cr a ha).more inc'
    · have go := D.step e he m
      have back : D.dist e.u z ≤ e.weight + D.dist e.v z :=
        D.step e.flip (Graph.flip_mem he) z
      rw [List.length_append,Rat.natCast_add,total,total_append]
      grind

/-- For any tree, find a compulsory set with covering radius tol and
a path packing on that set. The input graph and prices for growth may
be chosen later. -/
theorem anchors (tree : Builds G vs es) (D : Distances G) (ht : 0 ≤ tol) :
    ∃ a : Nat, ∃ A : List Nat, (a :: A).Nodup ∧ (a :: A) ⊆ vs ∧
      (∀ v ∈ vs, Near D tol (a :: A) v) ∧
      (((a :: A).length : Rat) - 2)*tol ≤ 4 * total Edge.weight es ∧
      ∀ i : Input, i.root = a → i.required = A → Nonempty (Skeleton i es) := by
  obtain ⟨r,ws,fs,fork,p,q⟩ := fork_of_builds tree
  have edges : fs ⊆ G.oriented := fun _ he => tree.in_graph (q.subset he)
  obtain ⟨cs,sub,cover,z,_,bound⟩ := fork.walk D ht edges r
  let marked := r :: cs
  let mark := fun w => decide (w ∈ marked)
  have hit : ∃ w ∈ ws, mark w = true :=
    ⟨r,fork.root,decide_eq_true List.mem_cons_self⟩
  obtain ⟨a⟩ := fork.compress hit
  have inc : marked ⊆ a.nodes := by
    intro x hx
    have member : x ∈ ws := by
      rcases List.mem_cons.mp hx with rfl | h
      · exact fork.root
      · exact sub h
    exact a.keep _ member (decide_eq_true hx)
  let ns := vs.filter (fun w => decide (w ∈ a.nodes))
  let tail := ns.erase a.top
  have ndns : ns.Nodup := tree.distinct.sublist List.filter_sublist
  have ndall : (a.top :: tail).Nodup :=
    List.nodup_cons.mpr ⟨ndns.not_mem_erase,ndns.erase _⟩
  have same (w : Nat) : w ∈ a.top :: tail ↔ w ∈ a.nodes := by
    by_cases eq : w = a.top
    · subst w
      simp [a.root]
    · rw [List.mem_cons,or_iff_right eq]
      unfold tail
      rw [List.mem_erase_of_ne eq]
      exact ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,
        fun h => List.mem_filter.mpr ⟨p.subset (a.subset h),decide_eq_true h⟩⟩
  refine ⟨a.top,tail,ndall,?_,?_,?_,?_⟩
  · intro x hx
    exact p.subset (a.subset ((same x).mp hx))
  · intro x hx
    exact (cover x (p.symm.subset hx)).more (fun _ hm => (same _).mpr (inc hm))
  · have nd : ws.Nodup := by
      exact (List.Perm.nodup_iff p).mpr tree.distinct
    have distinct := nd.sublist (List.filter_sublist (p := mark))
    have selected : ws.filter mark ⊆ marked := fun _ h =>
      of_decide_eq_true (List.mem_filter.mp h).2
    have le := length_subset distinct selected
    rw [← List.countP_eq_length_filter] at le
    have sz := a.size
    change ws.countP mark ≤ cs.length + 1 at le
    have card : (a.top :: tail).length ≤ 2 * (cs.length + 1) := by
      have short : (a.top :: tail).length ≤ a.nodes.length :=
        length_subset ndall (fun w h => (same w).mp h)
      omega
    have hc := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr card) ht
    rw [Rat.natCast_mul,Rat.natCast_add] at hc
    rw [D.self,total_perm Edge.weight q] at bound
    have := D.nonneg r z
    grind
  · intro i root req
    refine ⟨a.skeleton root ?_ q.symm⟩
    intro w
    rw [Input.fixed,root,req]
    exact same w

end KMST.Growth
