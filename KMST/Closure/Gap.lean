import KMST.Closure.Gate

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The two closure endpoints of one requirement change and the
invariants used between them. A leaf remembers its entry point only
in the proof. The algorithm will be able to scan for any legal step. -/
namespace KMST.Closure
open Growth

def whole : Site := ⟨fun _ => true,0,rfl⟩

def Hits (c : Site) (xs : List Nat) := ∃ x ∈ xs, c.side x = true

structure Gap where
  F : Tree
  D : List Site
  H : List Site
  Z : List Nat
  z : Nat

namespace Gap

def small (p : Gap) := close p.F p.D p.Z
def large (p : Gap) := close p.F p.D (p.z :: p.Z)
def part (p : Gap) (xs : List Nat) := restrict p.F (mark xs)

structure Valid (p : Gap) (G : Graph) : Prop where
  tree : Unordered G p.F
  fam : Family p.F p.H
  sub : p.D ⊆ p.H
  full : whole ∈ p.H
  fixed : p.Z ⊆ p.F.vertices
  ne : p.Z ≠ []
  request : p.z ∈ p.F.vertices

structure Exposed (p : Gap) (xs : List Nat) (v : Nat) : Prop where
  valid : v ∈ p.F.vertices
  missing : v ∉ xs
  uncovered : ∀ d ∈ p.D, d.side v = true → Hits d xs

def Conflict (p : Gap) (xs : List Nat) (c : Site) :=
  Hits c xs ∧ ∃ v, Exposed p xs v ∧ c.side v = true

def Leaf (p : Gap) (xs : List Nat) (q : Site) :=
  Avoids q p.Z ∧ boundary q (p.part xs).edges = 1

structure Goal (p : Gap) (xs : List Nat) (y : Nat) : Prop where
  aim : Exposed p xs y ∨ ((¬ ∃ v, Exposed p xs v) ∧ y = p.z)
  focus : ∀ c ∈ p.H, Conflict p xs c → c.side y = true

def AtEntry (p : Gap) (xs : List Nat) (q : Site) :=
  ∃ ys y S, ys ⊆ xs ∧ Avoids q ys ∧ (∀ v ∈ xs, v ∉ ys → q.side v = true) ∧
    Goal p ys y ∧ Joined p.F S ∧ S y = true ∧ (∃ v ∈ xs, S v = true) ∧
    ∀ v ∈ xs, S v = true → q.side v = true

structure Current (p : Gap) (xs : List Nat) (last : Nat) : Prop where
  distinct : xs.Nodup
  inside : xs ⊆ p.large.vertices
  keep : p.Z ⊆ xs
  joined : Joined p.F (mark xs)
  lastMem : last ∈ xs
  leaves : ∀ q ∈ p.D, Leaf p xs q → q.side last = true ∧ AtEntry p xs q
  conflicts : ∀ c ∈ p.H, Conflict p xs c → c.side last = true

variable {G : Graph} {p : Gap} {xs ys : List Nat} {last v y : Nat} {c q : Site}

theorem Valid.permissions (h : p.Valid G) : Family p.F p.D :=
  ⟨h.fam.1.sublist h.sub,fun _ hd => h.fam.2 _ (h.sub hd)⟩

theorem Valid.left (h : p.Valid G) : Pruning G p.D p.Z p.F p.small :=
  spec h.tree h.fixed h.ne _

theorem Valid.right (h : p.Valid G) : Pruning G p.D (p.z :: p.Z) p.F p.large :=
  spec h.tree (List.cons_subset.mpr ⟨h.request,h.fixed⟩) (by simp) _

theorem Valid.nested (h : p.Valid G) : p.small.vertices ⊆ p.large.vertices :=
  mono h.tree h.left h.permissions h.ne h.right (List.Subset.refl _) (by simp)

theorem Current.sub (cur : p.Current xs last) (h : p.Valid G) : xs ⊆ p.F.vertices :=
  List.Subset.trans cur.inside h.right.vertices.subset

theorem Current.tree (cur : p.Current xs last) (h : p.Valid G) : Unordered G (p.part xs) :=
  tree_of_joined h.tree cur.joined (cur.sub h cur.lastMem) (mark_mem.mpr cur.lastMem)

theorem exposed_iff : Exposed p xs v ↔
    v ∈ p.F.vertices ∧ v ∉ xs ∧ ¬ ∃ c ∈ p.D, c.side v = true ∧ Avoids c xs := by
  constructor
  · rintro ⟨hv,miss,openV⟩
    refine ⟨hv,miss,?_⟩
    rintro ⟨d,hd,hit,dis⟩
    obtain ⟨w,hw,yes⟩ := openV d hd hit
    rw [dis w hw] at yes;contradiction
  · rintro ⟨hv,miss,no⟩
    refine ⟨hv,miss,?_⟩
    intro d hd hit
    apply Classical.byContradiction
    intro bad
    exact no ⟨d,hd,hit,fun w hw => Bool.eq_false_iff.mpr (fun yes => bad ⟨_,hw,yes⟩)⟩

theorem Exposed.later (hv : p.Exposed ys v) (sub : ys ⊆ xs) (miss : v ∉ xs) :
    p.Exposed xs v := by
  refine ⟨hv.valid,miss,?_⟩
  intro d hd hit
  obtain ⟨w,hw,yes⟩ := hv.uncovered d hd hit
  exact ⟨_,sub hw,yes⟩

theorem Exposed.inside (hv : p.Exposed xs v) (h : p.Valid G) (sub : xs ⊆ p.large.vertices) :
    v ∈ p.large.vertices := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,hd,hit,dis⟩ := h.right.omitted v hv.valid no
  obtain ⟨w,hw,yes⟩ := hv.uncovered d hd hit
  rw [dis w (sub hw)] at yes;contradiction

theorem Goal.destination (g : Goal p xs y) (h : p.Valid G) (cur : p.Current xs last)
    (more : xs.length < p.large.vertices.length) : y ∈ p.large.vertices ∧ y ∉ xs := by
  rcases g.aim with exp|⟨none,rfl⟩
  · exact ⟨exp.inside h cur.inside,exp.missing⟩
  refine ⟨h.right.keep List.mem_cons_self,?_⟩
  intro hit
  have legal : Closed p.F p.D (p.z :: p.Z) xs := by
    refine ⟨cur.joined,List.cons_subset.mpr ⟨hit,cur.keep⟩,?_⟩
    intro v hv miss
    exact Classical.byContradiction (fun no => none ⟨_,exposed_iff.mpr ⟨hv,miss,no⟩⟩)
  have sub := least h.tree h.right h.permissions (by simp) legal
  exact Nat.not_le.mpr more (length_subset h.right.tree.distinct sub)

theorem start (h : p.Valid G) {r : Nat} (hr : r ∈ p.Z) :
    p.Current p.small.vertices r := by
  have a := h.left
  refine ⟨a.tree.distinct,h.nested,a.keep,(closed h.tree a).joined,a.keep hr,?_,?_⟩
  · intro q hq leaf
    have same : p.part p.small.vertices = p.small :=
      (marked_tree h.tree a.tree a.vertices a.edges).2
    obtain ⟨away,one⟩ := leaf
    rw [same] at one
    exact False.elim (a.done _ hq (removable_iff.mpr ⟨away,one⟩))
  · rintro c _ ⟨_,v,hv,_⟩
    exact False.elim ((exposed_iff.mp hv).2.2 (a.omitted _ hv.valid hv.missing))

end Gap
end KMST.Closure
