import KMST.Boost.Scaling

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

/-- Comparison trees are rooted at the compulsory root. -/
def Rooted (i : Input) (t : Tree) := Builds i.G t.vertices t.edges ∧ i.root ∈ t.vertices

theorem Comparison.rooted (h : Instance i B k O) (c : Comparison i O vs P Q) :
    ∃ t, Rooted i t ∧ t.cost ≤ total Edge.weight P ∧ missed i B vs t ≤ missing i B O vs := by
  have edges : P ⊆ i.G.oriented := fun _ he =>
    h.ready.optimal.1.tree.in_graph (c.divided.symm.subset (List.mem_append_left _ he))
  have span : Metric.Spans [i.root] P (i.root::on vs O.vertices) := by
    intro S hr eq w hw
    have root := hr _ List.mem_cons_self
    rcases List.mem_cons.mp hw with rfl|hw
    · exact root
    obtain ⟨yes,inside⟩ := List.mem_filter.mp hw
    exact (c.minimal.1 S eq w (.inr ⟨of_decide_eq_true inside,yes⟩)).trans root
  obtain ⟨tree,inc,cost⟩ := PrizeFlow.finish_tree P.length ⟨[i.root],[]⟩
    (Builds.start i.validRoot) edges span (Nat.le_refl _)
  refine ⟨_,⟨tree,inc List.mem_cons_self⟩,?_,?_⟩
  · simpa only [Tree.cost,total,Rat.zero_add] using cost
  · rw [h.missing_eq]
    apply collected_le h.setup
    intro w hw
    obtain ⟨mem,notin⟩ := List.mem_filter.mp hw
    refine List.mem_filter.mpr ⟨mem,decide_eq_true ?_⟩
    intro ho
    exact of_decide_eq_true notin (inc (List.mem_cons_of_mem _
      (List.mem_filter.mpr ⟨mem,decide_eq_true ho⟩)))

def penalty (i : Input) (vs : List Nat) (t : Tree) := reward i (off vs t.vertices)
def comparisonCost (i : Input) (vs : List Nat) (t : Tree) := t.cost + 3*penalty i vs t

def PredictionLemma (repair : Repair) :=
  ∀ (i : Input) (vs : List Nat), Connected i.G → Purchase.Complete i.G → vs ⊆ i.vertices →
    let a := (repair i vs).1
    let b := (repair i vs).2
    Rooted i a ∧ Rooted i b ∧
    ∀ t, Rooted i t →
      a.cost/2+3/2*penalty i vs a + 3/2*(b.cost/2+penalty i vs b) ≤
        (1+3/2*(σ/2))*comparisonCost i vs t

theorem PredictionLemma.bound {repair : Repair} (ok : PredictionLemma repair) :
    PredictionBound repair := by
  intro i B k O h _ vs valid _ _
  obtain ⟨a,b,cmp⟩ := ok i vs h.ready.connected h.complete valid
  refine ⟨a.1,b.1,?_⟩
  intro P Q c
  obtain ⟨t,tree,cheap,pays⟩ := c.rooted h
  have raw := cmp t tree
  let f := (repair i vs).1
  let g := (repair i vs).2
  have nz : unitCost B ≠ 0 := by have := h.setup.unit;grind
  have pe (t : Tree) : missed i B vs t * unitCost B = penalty i vs t := Rat.div_mul_cancel nz
  have ce (t : Tree) : priceOf B t * unitCost B = t.cost := Rat.div_mul_cancel nz
  have he (t : Tree) : half i B vs t * unitCost B = t.cost/2 + penalty i vs t := by
    rw [half,Rat.add_mul,pe,show ∀ x y : Rat, x/2*y = x*y/2 by intros;grind,ce]
  have p := Rat.mul_le_mul_of_nonneg_right pays (Rat.le_of_lt h.setup.unit)
  rw [pe] at p
  have fac : total Edge.weight P/unitCost B * unitCost B = total Edge.weight P :=
    Rat.div_mul_cancel nz
  have a1 := he f
  have a2 := he g
  have a3 := pe f
  constructor
  apply Rat.le_of_mul_le_mul_right _ h.setup.unit
  unfold comparisonCost σ at *
  unfold f g at *
  grind

end KMST.Boost
