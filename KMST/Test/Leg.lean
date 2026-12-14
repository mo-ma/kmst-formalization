import KMST.Test.Project

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

/-! A leg is either ordinary travel or one complete credited block.
A route can be read in either direction, with the edges of each leg
regarded as an undirected network. -/
structure Leg where
  src : Nat
  dst : Nat
  labels : List Nat
  edges : List Edge

def Leg.flip (a : Leg) : Leg := ⟨a.dst,a.src,a.labels,a.edges⟩
def Leg.pay (q : Scale) (a : Leg) := adjusted q a.labels a.edges

structure Legal (q : Scale) (G : Graph) (a : Leg) : Prop where
  src : a.src < G.n
  dst : a.dst < G.n
  lab : Labeled q G a.labels
  input : a.edges ⊆ G.oriented
  agree : ∀ S, PrizeFlow.Flat a.edges S → S a.src = S a.dst ∧
    ∀ u ∈ a.labels, S u = S a.src
  nn : 0 ≤ a.pay q
  cover : total Edge.weight a.edges ≤ a.pay q + fee q

inductive Journey (q : Scale) (G : Graph) : Nat → Nat → List Leg → Prop
  | nil {v} (hv : v < G.n) : Journey q G v v []
  | cons {a : Leg} {v} {as} (hd : Legal q G a) (tl : Journey q G a.dst v as) :
      Journey q G a.src v (a :: as)

def items (as : List Leg) := as.flatMap Leg.labels
def pool (as : List Leg) := as.flatMap Leg.edges
def backward (as : List Leg) := (as.map Leg.flip).reverse

def travel (G : Graph) (x y : Nat) : Leg := ⟨x,y,[],Metric.path G x y⟩
def blockLeg (G : Graph) (a : Block) : Leg := ⟨a.src,a.dst,a.ids,(a.tree G).edges⟩

def journey (G : Graph) (y : Nat) : Chain → Nat → List Leg
  | [], x => [travel G x y]
  | a :: bs, x => travel G x a.src :: blockLeg G a :: journey G y bs a.dst

variable {q : Scale} {G : Graph} {x y z : Nat} {a : Leg} {b : Block}
  {bs : Chain} {as cs : List Leg}

theorem Legal.flip (ok : Legal q G a) : Legal q G a.flip := by
  refine ⟨ok.dst,ok.src,ok.lab,ok.input,?_,ok.nn,ok.cover⟩
  intro S closed
  obtain ⟨eq,all⟩ := ok.agree _ closed
  exact ⟨eq.symm,fun _ h => (all _ h).trans eq⟩

theorem Journey.append (h : Journey q G x y as) (k : Journey q G y z cs) :
    Journey q G x z (as ++ cs) := by
  induction h with
  | nil => exact k
  | cons good _ ih => exact .cons good (ih k)

theorem Journey.reverse (h : Journey q G x y as) : Journey q G y x (backward as) := by
  induction h with
  | nil hv => exact .nil hv
  | cons good _ ih =>
    rw [backward,List.map_cons,List.reverse_cons]
    exact ih.append (.cons good.flip (.nil good.src))

theorem backward_ids (as : List Leg) : (items (backward as)).Perm (items as) := by
  induction as with
  | nil => exact .refl _
  | cons a as ih =>
    have eq : items (backward (a :: as)) = items (backward as) ++ a.labels := by
      simp [items,backward,Leg.flip]
    rw [eq]
    exact (ih.append_right _).trans List.perm_append_comm

theorem backward_edges (as : List Leg) : (pool (backward as)).Perm (pool as) := by
  induction as with
  | nil => exact .refl _
  | cons a as ih =>
    have eq : pool (backward (a :: as)) = pool (backward as) ++ a.edges := by
      simp [pool,backward,Leg.flip]
    rw [eq]
    exact (ih.append_right _).trans List.perm_append_comm

theorem backward_price (q : Scale) (as : List Leg) :
    total (Leg.pay q) (backward as) = total (Leg.pay q) as := by
  rw [backward,total_perm _ (List.reverse_perm _),total_map]
  rfl

theorem travel_pay (q : Scale) (G : Graph) (x y : Nat) :
    (travel G x y).pay q = Metric.distance G x y := by
  change Metric.distance G x y - reward * 0 = _
  rw [Rat.mul_zero];grind

theorem Failed.fee_nonneg (f : Failed q G) : 0 ≤ fee q :=
  Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt f.ok.1.pos)

theorem Failed.travel (f : Failed q G) (hx : x < G.n) (hy : y < G.n) :
    Legal q G (Test.travel G x y) := by
  have path := (Metric.shortest f.conn hx hy).1
  refine ⟨hx,hy,⟨by simp [Test.travel],by simp [Test.travel]⟩,path.input,
    fun S h => ⟨path.agree S h,by simp [Test.travel]⟩,?_,?_⟩
  · rw [travel_pay];exact Metric.nonneg _ _ _
  · rw [travel_pay]
    exact (show ∀ a b : Rat, 0 ≤ b → a ≤ a+b by intros;grind) _ _ f.fee_nonneg

theorem Failed.leg (f : Failed q G) (h : b ∈ blocks q G) : Legal q G (blockLeg G b) := by
  obtain ⟨src,dst,lab,_⟩ := blocks_spec h
  obtain ⟨tree,sub⟩ := (block_tree f.conn h).feasible
  have pos : 0 ≤ 2*q.upper := Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt f.ok.1.2.2.1)
  refine ⟨src,dst,lab,tree.in_graph,?_,Rat.le_trans pos (f.cost h),f.original h⟩
  intro S closed
  have same := tree.same_side (S := S) closed
  have root := sub List.mem_cons_self
  exact ⟨same _ root _ (sub (List.mem_cons_of_mem _ List.mem_cons_self)),
    fun _ h => same _ (sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) _ root⟩

theorem Failed.journey (f : Failed q G) (sub : bs ⊆ blocks q G) (hx : x < G.n) (hy : y < G.n) :
    Journey q G x y (Test.journey G y bs x) := by
  induction bs generalizing x with
  | nil => exact .cons (f.travel hx hy) (.nil hy)
  | cons a bs ih =>
    obtain ⟨ha,tail⟩ := List.cons_subset.mp sub
    have info := blocks_spec ha
    exact .cons (f.travel hx info.1) (.cons (f.leg ha) (ih tail info.2.1))

theorem journey_cost (G : Graph) (q : Scale) (x y : Nat) (bs : Chain) :
    total (Leg.pay q) (journey G y bs x) = fare q G y bs x := by
  induction bs generalizing x with
  | nil => rw [journey,total,total,travel_pay,Rat.add_zero];rfl
  | cons a bs ih =>
    rw [journey,total,total,travel_pay,ih,fare,← Rat.add_assoc];rfl

theorem journey_ids (G : Graph) (x y : Nat) (bs : Chain) : items (journey G y bs x) = ids bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons a bs ih => exact congrArg (a.ids ++ ·) (ih a.dst)

end KMST.Test
