import KMST.Growth.Load

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Reorganize the leaf-insertion representation as binary joins.
We retain the original vertices and edges up to permutation. -/
namespace KMST.Growth

inductive Fork : Nat → List Nat → List Edge → Prop where
  | leaf (v : Nat) : Fork v [v] []
  | join {l r : List Nat} {es fs : List Edge} (e : Edge)
      (left : Fork e.u l es) (right : Fork e.v r fs) :
      Fork e.u (l ++ r) (e :: (es ++ fs))

variable {v : Nat} {vs : List Nat} {es : List Edge}

theorem Fork.root (tree : Fork v vs es) : v ∈ vs := by
  induction tree with
  | leaf => simp
  | join _ _ _ ih _ => exact List.mem_append_left _ ih

theorem Fork.insert (tree : Fork v vs es) {e : Edge} (atU : e.u ∈ vs) :
    ∃ ws fs, Fork v ws fs ∧ ws.Perm (e.v::vs) ∧ fs.Perm (e::es) := by
  induction tree with
  | leaf w =>
    have eq : e.u = w := by simpa using atU
    subst w
    exact ⟨_,_,.join e (.leaf _) (.leaf _),List.Perm.swap _ _ _,.refl _⟩
  | @join l r ls rs f left right ih jh =>
    rcases List.mem_append.mp atU with h | h
    · obtain ⟨ws,fs,t,p,q⟩ := ih h
      refine ⟨_,_,.join f t right,p.append_right _, ?_⟩
      exact (List.Perm.cons f (q.append_right rs)).trans (.swap _ _ _)
    · obtain ⟨ws,fs,t,p,q⟩ := jh h
      refine ⟨_,_,.join f left t, (p.append_left l).trans List.perm_middle, ?_⟩
      exact (List.Perm.cons f ((q.append_left ls).trans List.perm_middle)).trans (.swap _ _ _)

theorem fork_of_builds {G : Graph} (b : Builds G vs es) :
    ∃ r ws fs, Fork r ws fs ∧ ws.Perm vs ∧ fs.Perm es := by
  induction b with
  | start => exact ⟨_,_,_,.leaf _,.refl _,.refl _⟩
  | @attach us gs e _ _ old _ ih =>
    obtain ⟨r,ws,fs,t,p,q⟩ := ih
    obtain ⟨ws',fs',t',p',q'⟩ := t.insert (e := e) (p.symm.subset old)
    exact ⟨r,ws',fs',t',p'.trans (.cons _ p),q'.trans (.cons _ q)⟩

/-- The interface of a partial compressed tree. The stem connects the
root of the uncompressed tree to the top marked node. -/
def Route (a b : Nat) (path : List Edge) :=
  ∀ f : Nat → Bool, f a ≠ f b → ∃ e ∈ path, f e.u ≠ f e.v

def Arc.inside (A : List Nat) (a : Arc) : Prop :=
  a.child ∈ A ∧ a.parent ∈ A ∧ Route a.child a.parent a.route

def CoversCuts (top : Nat) (A : List Nat) (as : List Arc) : Prop :=
  ∀ f : Nat → Bool, f top = false → (∃ v ∈ A, f v = true) →
    ∃ a ∈ as, f a.child = true ∧ f a.parent = false

structure Patch (mark : Nat → Bool) (r : Nat) (vs : List Nat) (es : List Edge) where
  top : Nat
  nodes : List Nat
  stem : List Edge
  arcs : List Arc
  unused : List Edge
  root : top ∈ nodes
  subset : nodes ⊆ vs
  keep : ∀ v ∈ vs, mark v = true → v ∈ nodes
  count : arcs.length + 1 = nodes.length
  size : nodes.length + 1 ≤ 2 * vs.countP mark
  toTop : Route top r stem
  valid : ∀ a ∈ arcs, a.inside nodes
  disjoint : es.Perm (stem ++ arcs.flatMap Arc.route ++ unused)
  covers : CoversCuts top nodes arcs

variable {mark : Nat → Bool} {l r : List Nat} {ls rs : List Edge} {e : Edge}

theorem Route.add {w : Nat} {path : List Edge} (p : Route w e.v path) :
    Route w e.u (e :: path) := by
  intro f diff
  by_cases neq : f w ≠ f e.v
  · obtain ⟨a,ha,hc⟩ := p f neq
    exact ⟨a,List.mem_cons_of_mem _ ha,hc⟩
  · exact ⟨e,List.mem_cons_self,by grind⟩

theorem Arc.inside_mono {A B : List Nat} {a : Arc} (h : a.inside A) (sub : A ⊆ B) :
    a.inside B := ⟨sub h.1,sub h.2.1,h.2.2⟩

def Patch.leaf (v : Nat) (m : mark v = true) : Patch mark v [v] [] where
  top := v
  nodes := [v]
  stem := []
  arcs := []
  unused := []
  root := by simp
  subset := List.Subset.refl _
  keep := fun _ h _ => h
  count := rfl
  size := by simp [m]
  toTop := by intro f diff; contradiction
  valid := by simp
  disjoint := .refl _
  covers := by unfold CoversCuts; simp

def Patch.left (a : Patch mark e.u l ls) (rs : List Edge)
    (off : ∀ v ∈ r, mark v ≠ true) : Patch mark e.u (l ++ r) (e :: (ls ++ rs)) where
  top := a.top
  nodes := a.nodes
  stem := a.stem
  arcs := a.arcs
  unused := e :: (a.unused ++ rs)
  root := a.root
  subset := fun _ hv => List.mem_append_left _ (a.subset hv)
  keep := by
    intro w hw m
    rcases List.mem_append.mp hw with h | h
    · exact a.keep w h m
    · exact False.elim (off w h m)
  count := a.count
  size := by rw [List.countP_append]; have := a.size; omega
  toTop := a.toTop
  valid := a.valid
  disjoint := by
    apply List.perm_iff_count.mpr
    intro z
    have := a.disjoint.count_eq z
    simp only [List.count_cons,List.count_append] at *
    omega
  covers := a.covers

def Patch.right (a : Patch mark e.v r rs) (ls : List Edge)
    (off : ∀ v ∈ l, mark v ≠ true) : Patch mark e.u (l ++ r) (e :: (ls ++ rs)) where
  top := a.top
  nodes := a.nodes
  stem := e :: a.stem
  arcs := a.arcs
  unused := ls ++ a.unused
  root := a.root
  subset := fun _ hv => List.mem_append_right _ (a.subset hv)
  keep := by
    intro w hw m
    rcases List.mem_append.mp hw with h | h
    · exact False.elim (off w h m)
    · exact a.keep w h m
  count := a.count
  size := by rw [List.countP_append]; have := a.size; omega
  toTop := a.toTop.add
  valid := a.valid
  disjoint := by
    apply List.perm_iff_count.mpr
    intro z
    have := a.disjoint.count_eq z
    simp only [List.count_cons,List.count_append] at *
    omega
  covers := a.covers

def Patch.join (a : Patch mark e.u l ls) (b : Patch mark e.v r rs) (u : e.u ∈ l) :
    Patch mark e.u (l ++ r) (e :: (ls ++ rs)) where
  top := e.u
  nodes := e.u :: (a.nodes ++ b.nodes)
  stem := []
  arcs := ⟨a.top,e.u,a.stem⟩ :: ⟨b.top,e.u,e::b.stem⟩ :: (a.arcs ++ b.arcs)
  unused := a.unused ++ b.unused
  root := List.mem_cons_self
  subset := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_append_left _ u
    · rcases List.mem_append.mp hw with ha | hb
      · exact List.mem_append_left _ (a.subset ha)
      · exact List.mem_append_right _ (b.subset hb)
  keep := by
    intro w hw m
    apply List.mem_cons_of_mem
    rcases List.mem_append.mp hw with hl | hr
    · exact List.mem_append_left _ (a.keep _ hl m)
    · exact List.mem_append_right _ (b.keep _ hr m)
  count := by
    simp only [List.length_cons,List.length_append]
    have := a.count
    have := b.count
    omega
  size := by
    rw [List.length_cons, List.length_append,List.countP_append]
    have := a.size
    have := b.size
    omega
  toTop := by intro f diff; contradiction
  valid := by
    intro c hc
    have al : a.nodes ⊆ e.u :: (a.nodes ++ b.nodes) := fun _ h =>
      List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have br : b.nodes ⊆ e.u :: (a.nodes ++ b.nodes) := fun _ h =>
      List.mem_cons_of_mem _ (List.mem_append_right _ h)
    simp only [List.mem_cons,List.mem_append] at hc
    rcases hc with rfl | rfl | ha | hb
    · exact ⟨al a.root,List.mem_cons_self,a.toTop⟩
    · exact ⟨br b.root,List.mem_cons_self,b.toTop.add⟩
    · exact Arc.inside_mono (a.valid c ha) al
    · exact Arc.inside_mono (b.valid c hb) br
  disjoint := by
    apply List.perm_iff_count.mpr
    intro z
    have := a.disjoint.count_eq z
    have := b.disjoint.count_eq z
    simp only [List.flatMap_cons,List.flatMap_append,List.nil_append,List.count_cons,
      List.count_append] at *
    omega
  covers := by
    intro f root hit
    obtain ⟨w,hw,on⟩ := hit
    simp only [List.mem_cons,List.mem_append] at hw
    rcases hw with rfl | ha | hb
    · grind
    · cases h : f a.top with
      | true => exact ⟨_,List.mem_cons_self,h,root⟩
      | false =>
        obtain ⟨c,hc,yes,no⟩ := a.covers f h ⟨_,ha,on⟩
        exact ⟨c,by simp [hc],yes,no⟩
    · cases h : f b.top with
      | true => exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,h,root⟩
      | false =>
        obtain ⟨c,hc,yes,no⟩ := b.covers f h ⟨_,hb,on⟩
        exact ⟨c,by simp [hc],yes,no⟩

theorem Fork.compress (tree : Fork v vs es) (hit : ∃ w ∈ vs, mark w = true) :
    Nonempty (Patch mark v vs es) := by
  induction tree with
  | leaf w =>
    have : mark w = true := by simpa using hit
    exact ⟨Patch.leaf w this⟩
  | @join l r ls rs f left right ih jh =>
    by_cases hl : ∃ w ∈ l, mark w = true
    · obtain ⟨a⟩ := ih hl
      by_cases hr : ∃ w ∈ r, mark w = true
      · obtain ⟨b⟩ := jh hr
        exact ⟨Patch.join a b left.root⟩
      · exact ⟨Patch.left a rs (fun w hw h => hr ⟨w,hw,h⟩)⟩
    · obtain ⟨w,hw,yes⟩ := hit
      rcases List.mem_append.mp hw with h | h
      · exact False.elim (hl ⟨_,h,yes⟩)
      · obtain ⟨b⟩ := jh ⟨_,h,yes⟩
        exact ⟨Patch.right b ls (fun z hz m => hl ⟨z,hz,m⟩)⟩

/-- Adding branch nodes at binary joins suffices. Repeated marks can be
ignored because activity only tests membership in the compulsory set. -/
def Patch.skeleton (a : Patch mark v vs es) {i : Input} (root : i.root = a.top)
    (fixed : ∀ x, x ∈ i.fixed ↔ x ∈ a.nodes) {fs : List Edge} (perm : fs.Perm es) :
    Skeleton i fs where
  arcs := a.arcs
  extra := a.stem ++ a.unused
  valid := by
    intro c hc
    obtain ⟨child,parent,route⟩ := a.valid c hc
    exact ⟨(fixed _).mpr child,(fixed _).mpr parent,route⟩
  disjoint := by
    apply List.perm_iff_count.mpr
    intro e
    have := a.disjoint.count_eq e
    have := perm.count_eq e
    simp only [List.count_append] at *
    omega
  spans := by
    intro f hf h
    rw [root] at hf
    obtain ⟨w,hw,m⟩ := h
    exact a.covers f hf ⟨_,(fixed _).mp hw,m⟩

end KMST.Growth
