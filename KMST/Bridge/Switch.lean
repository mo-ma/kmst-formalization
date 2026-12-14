import KMST.Bridge.Permissions

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Join both sequences of permission changes by a sequence of
fundamental exchanges, using four one-requirement gaps per exchange. -/
namespace KMST.Bridge
open Growth Closure Param Search

def endpoints (i : Input) (F : Tree) (H D : List Site) (e : Edge) : List Gap :=
  [⟨F,D,H,i.fixed,e.v⟩,⟨F,D,H,e.v::i.fixed,e.u⟩]

def across (i : Input) (H D : List Site) (m : Move) : List Gap :=
  endpoints i m.source H D m.add ++ endpoints i m.dest H D m.drop

def middle (i : Input) (F R : Tree) : List Gap :=
  (transform F R (core i)).flatMap (across i (core i) (refined i))

def route (i j l : Input) : List Gap :=
  (side i j ++ middle i (raw j) (raw l)) ++ side i l

def transition (i j l : Input) (k : Nat) : Tree := choose k (route i j l)

variable {i : Input} {H D : List Site} {F R : Tree} {e f : Edge}
  {ms : List Move} {p : Form} {x y z : Rat} {k : Nat} {tol : Rat}

theorem Base.ends (h : Base i F H) (pd : Permitted i H D)
    (hu : e.u ∈ F.vertices) (hv : e.v ∈ F.vertices) :
    Route i (size F D i.fixed) (size F D (protect e i.fixed)) (endpoints i F H D e) := by
  have right := h.one pd hu (Z := e.v::i.fixed) (r := e.v) (by simp)
      (List.Subset.refl _) List.mem_cons_self hv
  exact (h.first pd hv).append right

theorem chain_route (h : Base i F H) (target : Base i R H) (pd : Permitted i H D)
    (chain : Chain i.G R H F ms) : Route i (size F D i.fixed) (size R D i.fixed)
      (ms.flatMap (across i H D)) := by
  induction chain with
  | done same =>
    exact route_eq (close_perm h.tree target.tree (h.full.trans target.full.symm) same
      (h.perms pd) (target.perms pd) h.keep (by simp [Input.fixed]))
  | @step F f e ms ex enters tree fam tail ih =>
    have next : Base i (replaceEdge F f e) H := by
      refine ⟨tree,h.full,h.fixed,?_,fam,h.top,h.live⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact target.tight _ enters
      · exact h.tight _ (List.erase_subset ha)
    obtain ⟨eu,ev⟩ := tree.ends e ex.entering
    obtain ⟨fu,fv⟩ := h.tree.ends f ex.leaving
    have left := h.ends (e := e) pd eu ev
    have right := (next.ends (e := f) pd fu fv).symm
    have eq := ex.align h.tree tree (h.perms pd) (next.perms pd) h.keep
    have step := (left.end_eq (congrArg List.length eq)).append right
    exact step.append (ih next)

theorem core_base {j : Input} (h : Base i F (family i j)) : Base i F (core i) := by
  have sub : core i ⊆ family i j := by simp [family]
  exact ⟨h.tree,h.full,h.fixed,h.tight,⟨h.fam.1.sublist sub,fun _ hd => h.fam.2 _ (sub hd)⟩,
    List.mem_cons_self,active_core i⟩

theorem route_spec (left : Limiting i p x z) (right : Limiting i p y z)
    (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) :
    let u := point i p z
    let j := point i p x
    let l := point i p y
    Route u (pruned j).vertices.length (pruned l).vertices.length (route u j l) := by
  have a := core_base (sampleBase left conn valid)
  have b := core_base (sampleBase right conn valid)
  have path := (transform_spec a.tree b.tree rfl a.fam b.fam).1
  have steps := chain_route a b (commonPerm left conn) path
  exact ((side_spec left conn valid).append steps).append (side_spec right conn valid).symm

theorem transition_spec (left : Limiting i p x z) (right : Limiting i p y z)
    (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) (short : Short i tol)
    (lo : (pruned (point i p x)).vertices.length < k)
    (hi : k ≤ (pruned (point i p y)).vertices.length) :
    let u := point i p z
    let t := transition u (point i p x) (point i p y) k
    Unordered i.G t ∧ i.fixed ⊆ t.vertices ∧ t.vertices.length = k ∧
      SizeCost (lower u (run u).trace k) tol t.cost :=
  (route_spec left right conn valid).choose_spec lo hi short

theorem side_count (i j : Input) : (side i j).length ≤
    (core i).length + 2 * j.G.n ^ 2 := by
  have a := remove_length (raw j) (family i j) i.fixed (inactive j) (refined i)
  have b := remove_length (raw j) (family i j) i.fixed (refined i) (inactive j)
  have le : (refined i).length ≤ (core i).length := List.length_filter_le _ _
  have := inactive_count j
  rw [side,List.length_append];omega

theorem route_count (left : Limiting i p x z) (right : Limiting i p y z)
    (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) :
    (route (point i p z) (point i p x) (point i p y)).length ≤ 8 * i.G.n ^ 2 + 6 * i.G.n := by
  let u := point i p z
  let j := point i p x
  let l := point i p y
  have a := core_base (sampleBase left conn valid)
  have b := core_base (sampleBase right conn valid)
  have len : (transform (raw j) (raw l) (core u)).length + 1 ≤ i.G.n := by
    have h := (transform_spec a.tree b.tree rfl a.fam b.fam).2
    simpa only [raw,Input.vertices,List.length_range] using h
  have four (ms : List Move) : (ms.flatMap (across u (core u) (refined u))).length = 4*ms.length := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 4 + _ = _
      omega
  have lx : (side u j).length ≤ (core u).length + 2 * i.G.n ^ 2 := side_count u j
  have ly : (side u l).length ≤ (core u).length + 2 * i.G.n ^ 2 := side_count u l
  have coreSize : (core u).length ≤ 1 + i.G.n + 2 * i.G.n ^ 2 := core_count u
  change (route u j l).length ≤ _
  rw [route,List.length_append,List.length_append,middle,four]
  omega

end KMST.Bridge
