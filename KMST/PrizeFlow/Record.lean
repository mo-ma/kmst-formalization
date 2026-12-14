import KMST.PrizeFlow.Scan

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth

def Snapshot (x : Band) (es ls : List Edge) :=
  ∃ later past, es = later ++ past ∧ Generates x.part (past ++ ls) ∧
    ∀ e ∈ past, x.original.color e.u = x.original.color e.v

def Funded (i : Input) (o : Offer) :=
  o.endpoints.valid i ∧ Builds i.G o.path.vertices o.path.edges ∧
    o.endpoints.nodes ⊆ o.path.vertices ∧ 0 < o.drop ∧ o.path.cost ≤ explicit.alpha * o.drop

structure Record (i : Input) (a : Budget) (p : Population) : Prop where
  generated : Generates a.cash (p.edges ++ links p.deals)
  snap : ∀ x ∈ p.bands, Snapshot x p.edges (links p.deals)
  tight : ∀ e ∈ p.edges, e ∈ i.G.edges ∧ e.weight ≤ mass a.trace (crosses e)
  good : ∀ o ∈ p.deals, Funded i o

variable {i : Input} {p : Population} {a : Budget} {s : State Population}
  {x : Band} {es ls : List Edge} {test : Test} {z : Alarm} {o : Offer}

theorem Record.paid (h : Record i s.budget s.data) (ok : Valid i s)
    (ch : Chain i s.budget.cash s.shadow s.data.bands) (off : Certified i s o) :
    Record i (s.budget.add i o.endpoints explicit.beta o.drop)
      (purchase i s.budget.cash s.data o) := by
  refine ⟨h.generated.add ok.budget.regular _ _,?_,h.tight,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨later,past,eq,gen,prev⟩ := h.snap _ hx
    exact ⟨later,past,eq,gen.add (ch.regular _ hx) _ _,prev⟩
  · exact List.forall_mem_cons.mpr ⟨⟨off.allowed.1,off.tree,off.endpoints,
      off.allowed.2.2,off.cost⟩,h.good⟩

theorem Record.advanced (h : Record i a p) {d : Rat} (nn : 0 ≤ d) :
    Record i (a.advance i d) (wait i a.cash d p) := by
  refine ⟨h.generated,?_,?_,h.good⟩
  · intro x hx
    change x ∈ addBand a.cash d p.bands at hx
    unfold addBand at hx
    split at hx
    · rcases List.mem_append.mp hx with old|new
      · exact h.snap _ old
      obtain rfl := List.mem_singleton.mp new
      exact ⟨[],p.edges,rfl,h.generated,fun _ he =>
        h.generated.edge (List.mem_append_left _ he)⟩
    · exact h.snap _ hx
  · intro e he
    obtain ⟨mem,le⟩ := h.tight _ he
    refine ⟨mem,?_⟩
    change e.weight ≤ mass (extend a.trace (group i a.cash) d) (crosses e)
    rw [mass_extend]
    have := Rat.mul_nonneg nn (rate_nonneg (group i a.cash) (crosses e))
    grind

theorem Record.ordinary_step (h : Record i a p) (reg : Regular i a.cash) (cap : Bounded i a.trace)
    (ev : next i a = some z) :
    Record i (act i a z explicit.beta) (ordinary i a.cash p z) := by
  have paid := affordable ev cap
  have prev := h.advanced paid.1
  simp only [act,ordinary]
  cases item : z.item with
  | payer _ => exact prev
  | edge e =>
    obtain ⟨mem,_,eq⟩ := edge_hit ev cap item
    refine ⟨prev.generated.next (reg.spend paid) e _,?_,?_,prev.good⟩
    · intro x hx
      obtain ⟨later,past,eq,gen,prior⟩ := prev.snap x hx
      exact ⟨e :: later,past,congrArg (List.cons e) eq,gen,prior⟩
    · exact List.forall_mem_cons.mpr ⟨⟨mem,(show e.weight ≤ mass (a.advance i z.time).trace (crosses e) by rw [eq]; exact Rat.le_refl)⟩,prev.tight⟩

theorem execution_record (oracle : Oracle test i) :
    let s := (execute i (strategy test)).1
    Record i s.budget s.data := by
  refine (execute_induction (P := strategy test)
    (R := fun s => Ready test i s ∧ Record i s.budget s.data)
    ⟨initial_ready _ _,⟨Generates.initial _,by simp [initial,strategy,openRows],
      by simp [initial,strategy,openRows],by simp [initial,strategy,openRows]⟩⟩ ?_).2
  intro s e ok hs ev
  refine ⟨hs.1.step oracle ok ev,?_⟩
  have sel := selected ev
  cases e with
  | ordinary z => exact hs.2.ordinary_step ok.budget.regular ok.cap sel.1
  | extra o =>
    have cert := hs.1.proposal oracle (Option.filter_eq_some_iff.mp sel.1).1
    exact hs.2.paid ok hs.1.ok.chain cert

end KMST.PrizeFlow
