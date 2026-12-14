import KMST.Test.Unroll

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

def Attached (x y : Nat) (es : List Edge) :=
  ∀ S, PrizeFlow.Flat es S → S x = S y ∧ ∀ e ∈ es, S e.u = S x

variable {G : Graph} {q : Scale} {es fs : List Edge} {vs : List Nat}
  {e : Edge} {x y z : Nat} {bs : Chain} {a : Block}

theorem Attached.reverse (h : Attached x y es) (perm : fs.Perm es) : Attached y x fs := by
  intro S closed
  obtain ⟨eq,all⟩ := h S (fun _ he => closed _ (perm.symm.subset he))
  exact ⟨eq.symm,fun _ he => (all _ (perm.subset he)).trans eq⟩

theorem Attached.append (h : Attached x y es) (k : Attached y z fs) : Attached x z (es ++ fs) := by
  intro S closed
  obtain ⟨left,right⟩ := PrizeFlow.flat_append.mp closed
  obtain ⟨l,u⟩ := h S left
  obtain ⟨r,v⟩ := k S right
  refine ⟨l.trans r,?_⟩
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact u _ h
  · exact (v _ h).trans l.symm

theorem walk_attached (h : Walk G x y es) : Attached x y es := by
  induction h with
  | stay => exact fun _ _ => ⟨rfl,by simp⟩
  | @step e v es _ _ ih =>
    have one : Attached e.u e.v [e] := fun _ closed => ⟨closed _ List.mem_cons_self,by simp⟩
    exact one.append ih

theorem endpoints (b : Builds G vs es) (he : e ∈ es) : e.u ∈ vs ∧ e.v ∈ vs := by
  induction b with
  | start => contradiction
  | attach _ _ old _ ih =>
    rcases List.mem_cons.mp he with rfl|h
    · exact ⟨List.mem_cons_of_mem _ old,List.mem_cons_self⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

theorem block_attached (conn : Connected G) (ha : a ∈ blocks q G) :
    Attached a.src a.dst (a.tree G).edges := by
  obtain ⟨tree,sub⟩ := (block_tree conn ha).feasible
  intro S closed
  have eq := tree.same_side (S := S) closed
  have left := sub List.mem_cons_self
  exact ⟨eq _ left _ (sub (List.mem_cons_of_mem _ List.mem_cons_self)),
    fun _ h => eq _ (endpoints tree h).1 _ left⟩

theorem journey_attached (conn : Connected G) (sub : bs ⊆ blocks q G)
    (hx : x < G.n) (hy : y < G.n) : Attached x y (pool (journey G y bs x)) := by
  induction bs generalizing x with
  | nil =>
    simp only [journey,pool,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact walk_attached (Metric.shortest conn hx hy).1
  | cons b bs ih =>
    obtain ⟨hb,tail⟩ := List.cons_subset.mp sub
    obtain ⟨src,dst,_⟩ := blocks_spec hb
    exact (walk_attached (Metric.shortest conn hx src).1).append
      ((block_attached conn hb).append (ih tail dst))

theorem recipe_attached (conn : Connected G) (he : e ∈ (change q G).oriented) :
    Attached e.u e.v (pool (recipe q G e)) := by
  obtain ⟨hu,hv⟩ := Graph.oriented_bounds he
  rw [recipe]
  split
  · exact walk_attached (Walk.one (by assumption : e ∈ G.oriented))
  split
  · exact journey_attached conn (best_spec q G e.u e.v).1.valid hu hv
  · exact (journey_attached conn (best_spec q G e.v e.u).1.valid hv hu).reverse (backward_edges _)

end KMST.Test
