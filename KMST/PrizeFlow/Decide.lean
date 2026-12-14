import KMST.PrizeFlow.Labels

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth Support

def query (test : Test) (i : Input) (w : Weight Row) := test i w.item.prior w.item.labels

def proposeConnection (test : Test) (i : Input) (s : State Population) :=
  (s.data.rows.findSome? (query test i)).map (fun c =>
    Offer.mk c.ends c.path (D i s.data.bands c.ends))

def strategy (test : Test) : Strategy Population :=
  ⟨openRows,proposeConnection test,evolve⟩

structure Certified (i : Input) (s : State Population) (o : Offer) : Prop where
  allowed : Allowed i s o
  active : Joined i s.data.bands o.endpoints
  price : o.drop = D i s.data.bands o.endpoints
  tree : Builds i.G o.path.vertices o.path.edges
  endpoints : o.endpoints.nodes ⊆ o.path.vertices
  cost : o.path.cost ≤ explicit.alpha * o.drop

structure Ready (test : Test) (i : Input) (s : State Population) : Prop where
  ok : Coherent i s.budget s.shadow s.data
  rows : ∀ w ∈ s.data.rows, Prepared test i s.data.bands w.item

structure Oracle (test : Test) (i : Input) : Prop where
  tests : Tests test
  conn : Connected i.G
  complete : Purchase.Complete i.G

variable {i : Input} {s : State Population} {test : Test} {w : Weight Row} {o : Offer}

theorem Ready.result (ready : Ready test i s) (oracle : Oracle test i) (hw : w ∈ s.data.rows) :
    match query test i w with
    | some c => Positive i w.item.prior w.item.labels c
    | none => Negative i w.item.labels :=
  oracle.tests i oracle.conn oracle.complete _ _ (ready.rows w hw).old
    ((ready.ok.aligned w hw).labeling ready.ok.chain) (ready.rows w hw).prior

theorem Ready.proposal (ready : Ready test i s) (oracle : Oracle test i)
    (yes : proposeConnection test i s = some o) : Certified i s o := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨w,hw,hc⟩ := List.exists_of_findSome?_eq_some hc
  have success := ready.result oracle hw
  rw [hc] at success
  have ok : Positive i w.item.prior w.item.labels c := success
  have al := ready.ok.aligned w hw
  have active := joined_of_changed al (ready.rows _ hw) ok
  obtain ⟨pos,le⟩ := available_weight al ready.ok.chain ok active
  have gt : 0 < D i s.data.bands c.ends := by grind
  have alpha : 0 ≤ explicit.alpha := by have := parameters_valid.alphaLo;grind
  exact ⟨⟨ok.valid,ready.ok.chain.distinct_endpoints gt,gt⟩,active,rfl,ok.tree,ok.cover,
    Rat.le_trans ok.cheap (Rat.mul_le_mul_of_nonneg_left le alpha)⟩

theorem Ready.no (ready : Ready test i s) (oracle : Oracle test i)
    (no : select i (strategy test) s = none) (hw : w ∈ s.data.rows) :
    query test i w = none := by
  have neg : proposeConnection test i s = none := by
    cases hit : proposeConnection test i s with
    | none => rfl
    | some c =>
      have guard := (ready.proposal oracle hit).allowed
      exact False.elim (Option.filter_eq_none_iff.mp no _ hit (decide_eq_true guard))
  exact List.findSome?_eq_none_iff.mp (Option.map_eq_none_iff.mp neg) _ hw

theorem Ready.negative (ready : Ready test i s) (oracle : Oracle test i)
    (no : select i (strategy test) s = none) (hw : w ∈ s.data.rows) :
    Negative i w.item.labels := by
  have result := ready.result oracle hw
  rw [ready.no oracle no hw] at result
  exact result

theorem initial_ready (i : Input) (test : Test) : Ready test i (initial i (strategy test)) := by
  refine ⟨initial_coherent i,?_⟩
  intro w hw
  change w ∈ (openRows i).rows at hw
  simp only [openRows,pureRow,List.mem_singleton] at hw
  subst w
  exact ⟨Or.inl rfl,⟨rfl,fun _ _ => Rat.le_refl⟩,fun _ _ _ _ => by intro _ h;contradiction⟩

end KMST.PrizeFlow
