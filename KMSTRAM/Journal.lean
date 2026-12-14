import KMSTRAM.ApplyEvent

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.RAM
open Growth PrizeFlow Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {s u₁ : ι → Cash} {d : ι → Rat} {us vs : ι → List Nat} {v : ι → Nat}
  {E : ι → PrizeFlow.Set} {a : ι → Budget} {b : ι → Band} {bs : ι → List Band}
  {r : ι → Row} {rs : ι → List (Support.Weight Row)} {f : ι → PrizeFlow.Frame}
  {o : ι → Offer} {es : ι → List Edge} {e : ι → Edge}
  {z : ι → Alarm} {pop : ι → Population} {st : ι → PrizeFlow.State Population}

def saved (G : Graph) (o : Offer) := KMST.Test.Joins G o.endpoints.nodes o.path ∧ o.endpoints.nodes.Nodup

theorem saved_offer {i : Input} {s : PrizeFlow.State Population} {o : Offer}
    (ready : Ready oracleTest i s) (oracle : Oracle oracleTest i)
    (yes : PrizeFlow.select i policy s = some o) : saved i.G o := by
  rw [select_eq ready oracle] at yes
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨w,hw,hc⟩ := List.exists_of_findSome?_eq_some hc
  have success := ready.result oracle hw
  rw [hc] at success
  exact ⟨⟨success.tree,success.cover⟩,success.distinct⟩

structure Journal (i : Input) (m : Nat) (s : PrizeFlow.State Population) : Prop where
  trace : s.budget.trace.length ≤ (i.G.n+1)*m
  count : s.data.edges.length ≤ m
  added : s.data.deals.length ≤ m
  edges : s.data.edges ⊆ i.G.edges
  deals : ∀ o ∈ s.data.deals, saved i.G o

namespace Journal
variable {i : Input} {s : PrizeFlow.State Population} {m : Nat}

theorem grow (h : Journal i m s) : Journal i (m+1) s :=
  ⟨Nat.le_trans h.trace (Nat.mul_le_mul_left _ (Nat.le_succ _)),Nat.le.step h.count,
    Nat.le.step h.added,h.edges,h.deals⟩

theorem ordinary (h : Journal i m s) (ok : Valid i s) {z : Alarm}
    (ev : PrizeFlow.next i s.budget = some z) :
    Journal i (m+1) (applyEvent i policy s (.ordinary z)) := by
  have trace : (s.budget.advance i z.time).trace.length ≤ (i.G.n+1)*(m+1) := by
    simp only [Budget.advance,Growth.extend,List.length_append,List.length_map,PrizeFlow.group,
      PrizeFlow.team,List.length_cons,Nat.mul_succ]
    have := paying_bound i s.budget.cash
    have := h.trace
    omega
  simp only [applyEvent,policy,strategy,evolve,act,PrizeFlow.ordinary]
  cases eq : z.item with
  | payer _ => exact ⟨trace,h.grow.count,h.grow.added,h.edges,h.deals⟩
  | edge e =>
    have mem := (edge_hit ev ok.cap eq).1
    exact ⟨trace,Nat.succ_le_succ h.count,h.grow.added,List.cons_subset.mpr ⟨mem,h.edges⟩,h.deals⟩

theorem step (h : Journal i m s) (ok : Valid i s) (ready : Ready oracleTest i s)
    (oracle : Oracle oracleTest i) {e : PrizeFlow.Event} (hit : PrizeFlow.event i policy s = some e) :
    Journal i (m+1) (applyEvent i policy s e) := by
  have sel := PrizeFlow.selected hit
  cases e with
  | ordinary z => exact h.ordinary ok sel.1
  | extra o => exact ⟨h.grow.trace,h.grow.count,Nat.succ_le_succ h.added,h.edges,
      List.forall_mem_cons.mpr ⟨saved_offer ready oracle sel.1,h.deals⟩⟩

theorem atTime (oracle : Oracle oracleTest i) (m : Nat) :
    let s := Bit.snapshot i oracleTest m
    Journal i m s ∧ Valid i s ∧ Ready oracleTest i s := by
  induction m with
  | zero =>
    refine ⟨?_,initial_valid i policy,initial_ready i oracleTest⟩
    exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,List.nil_subset _,by intro _ h;contradiction⟩
  | succ m ih =>
    let prev := Bit.snapshot i oracleTest m
    have eq : Bit.snapshot i oracleTest (m+1) = RoundRun.advance i prev :=
      Bit.loop_one_more i oracleTest _ m
    obtain ⟨h,ok,ready⟩ := ih
    dsimp only
    rw [eq,RoundRun.advance]
    cases hit : PrizeFlow.event i policy prev with
    | none => exact ⟨h.grow,ok,ready⟩
    | some e => exact ⟨h.step ok ready oracle hit,(ok.step hit).1,ready.step oracle ok hit⟩

end Journal
end KMST.RAM
