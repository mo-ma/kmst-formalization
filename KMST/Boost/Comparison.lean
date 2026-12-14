import KMST.Boost.Early

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

structure Comparison (i : Input) (O : Tree) (vs : List Nat) (P Q : List Edge) : Prop where
  divided : O.edges.Perm (P++Q)
  minimal : Minimal i.root (terminals i O.vertices vs) P

theorem Instance.compare (h : Instance i B k O) (vs : List Nat) :
    ∃ P Q, Comparison i O vs P Q := by
  have paths : Connects i.root (terminals i O.vertices vs) O.edges := by
    intro f agree v hv
    have mem : v ∈ O.vertices := hv.elim (fun h' => h.ready.fixed h') And.left
    exact h.ready.optimal.1.tree.same_side agree v mem i.root (h.ready.fixed List.mem_cons_self)
  obtain ⟨P,Q,perm,minimal⟩ := thin paths
  exact ⟨P,Q,perm,minimal⟩

def avoid (i : Input) (k : Nat) (vs : List Nat) :=
  First.value i k - mass (run i).trace (discount i vs)
def left (i : Input) (k : Nat) (B : Rat) (vs : List Nat) := avoid i k vs / unitCost B
def collected (i : Input) (B : Rat) (vs : List Nat) := funds i B (outside i vs)
def missing (i : Input) (B : Rat) (O : Tree) (vs : List Nat) := funds i B (extra i O.vertices vs)
def slack (i : Input) (B : Rat) (O : Tree) (vs : List Nat) (P : List Edge) :=
  total Edge.weight P / unitCost B - collected i B vs - 2*reserve i B + missing i B O vs
def delta (i : Input) (k : Nat) (B : Rat) (O : Tree) :=
  (mass (run i).trace (meets i O.vertices) - First.value i k) / unitCost B

theorem Setup.parcels (h : Setup i B k) (tree : Builds i.G t.vertices t.edges) :
    F i k B (pieces i B t) = left i k B t.vertices := by
  have cover := (packages_spec tree h.short h.hpos).2.1
  have eq : mark i (pieces i B t) = discount i t.vertices := by
    funext c
    have same : ((pieces i B t).flatMap Parcel.nodes).any c.side = t.vertices.any c.side := by
      rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
      simp only [pieces,cover]
    rw [mark,discount,same]
    rfl
  rw [F,credit,eq];rfl

theorem Later.instanceAt (l : Later i j v) (h : Instance i B k O) : Instance j B k O := by
  obtain ⟨p,x,rfl⟩ := l.repriced
  exact h.atPoint p x

theorem Instance.delta_nn (h : Instance i B k O) : 0 ≤ delta i k B O := by
  obtain ⟨lo,hi,_⟩ := (run_spec i).1.dual.lower_bound h.ready.optimal.1 h.ready.fixed
  apply div_nn h.setup.unit
  unfold First.value
  grind

theorem Comparison.early (c : Comparison i O vs P Q) (h : Instance i B k O) :
    0 ≤ slack i B O vs P := by
  obtain ⟨sk⟩ := h.ready.paths i rfl rfl
  have raw := early_charge h.ready.optimal.1.tree h.ready.fixed c.minimal.1 c.divided sk
  have eq (x : Rat) : x/unitCost B*unitCost B=x := Rat.div_mul_cancel
    (by have := h.setup.unit;grind)
  have := eq (total Edge.weight P)
  have := eq (mass (run i).trace (assigned i i.fixed))
  have := eq (mass (run i).trace (assigned i (outside i vs)))
  have := eq (mass (run i).trace (assigned i (extra i O.vertices vs)))
  apply Rat.le_of_mul_le_mul_right _ h.setup.unit
  unfold slack collected reserve missing funds
  grind

end KMST.Boost
