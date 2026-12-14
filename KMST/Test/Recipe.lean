import KMST.Test.Recover

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

def plain (e : Edge) : Leg := ⟨e.u,e.v,[],[e]⟩

def optimized (q : Scale) (G : Graph) (x y : Nat) :=
  journey G y (bestRoute q G x y) x

def recipe (q : Scale) (G : Graph) (e : Edge) :=
  if e ∈ G.oriented then [plain e]
  else if e = link q G e.u e.v then optimized q G e.u e.v
  else backward (optimized q G e.v e.u)

def reclaim (q : Scale) (G : Graph) (seen : List Nat) (e : Edge) :=
  recover seen (recipe q G e)

structure Pays (q : Scale) (G : Graph) (seen : List Nat) (e : Edge) (r : Recovery) : Prop where
  away : ∀ u ∈ r.charged, u ∉ seen
  input : r.edges ⊆ G.oriented
  labeled : Labeled q G r.charged
  paid : total Edge.weight r.edges ≤ e.weight + reward * total q.h r.charged
  reach : ∀ S : Nat → Bool, (∀ v ∈ seen, S v = true) → S e.u = true →
    PrizeFlow.Flat r.edges S → S e.v = true ∧ ∀ v ∈ r.charged, S v = true

variable {q : Scale} {G : Graph} {e : Edge} {x y : Nat}
  {as : List Leg} {seen : List Nat} {r : Recovery}

theorem Failed.optimized (f : Failed q G) (hx : x < G.n) (hy : y < G.n) :
    Journey q G x y (Test.optimized q G x y) ∧
    (items (Test.optimized q G x y)).Nodup ∧
    (link q G x y).weight = fee q + total (Leg.pay q) (Test.optimized q G x y) := by
  refine ⟨f.journey (best_spec q G x y).1.valid hx hy,?_,?_⟩
  · rw [Test.optimized,journey_ids];exact f.unique hx hy
  · rw [f.link_eq,quote,Test.optimized,journey_cost]

theorem Recovered.pay (h : Recovered q G e.u e.v as seen r) (f : Failed q G)
    (price : e.weight = fee q + total (Leg.pay q) as) : Pays q G seen e r := by
  refine ⟨h.away,h.input,h.labeled,?_,fun S old he => h.reach S old (fun _ => he)⟩
  rw [price]
  exact (show ∀ a b c d : Rat, ∀ z : Bool, a ≤ b+c+(if z then d else 0) →
    0 ≤ d → a ≤ (d+b)+c by intros;grind)
      _ _ _ _ _ h.paid f.fee_nonneg

theorem Failed.reclaimed (f : Failed q G) (he : e ∈ (change q G).oriented) (seen : List Nat) :
    Pays q G seen e (reclaim q G seen e) := by
  obtain ⟨hu,hv⟩ := Graph.oriented_bounds he
  change e.u < G.n at hu
  change e.v < G.n at hv
  rw [reclaim,recipe]
  split
  · rename_i mem
    have eq : recover seen [plain e] = ⟨[],[e],false⟩ := rfl
    rw [eq]
    refine ⟨by simp,List.cons_subset.mpr ⟨mem,by simp⟩,⟨by simp,by simp⟩,?_,?_⟩
    · simp [total,Rat.mul_zero,Rat.add_zero]
    · intro S _ src closed
      exact ⟨(closed _ List.mem_cons_self).symm.trans src,by simp⟩
  · rename_i old
    split
    · rename_i pos
      obtain ⟨j,nd,cost⟩ := f.optimized hu hv
      exact Recovered.pay (e := e) (j.recovered nd seen) f ((congrArg Edge.weight pos).trans cost)
    · rename_i rev
      have eq := ((edge_cases he).resolve_left old).resolve_left rev
      obtain ⟨j,nd,cost⟩ := f.optimized hv hu
      refine Recovered.pay (e := e) (j.reverse.recovered ((backward_ids _).nodup_iff.mpr nd) seen) f ?_
      rw [backward_price,← cost]
      have same := congrArg Edge.weight eq
      exact same

theorem reclaim_first (q : Scale) (G : Graph) (e : Edge) :
    reclaim q G [] e = ⟨items (recipe q G e),pool (recipe q G e),false⟩ :=
  recover_fresh (by simp)

end KMST.Test
