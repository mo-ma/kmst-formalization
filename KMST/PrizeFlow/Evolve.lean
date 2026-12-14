import KMST.PrizeFlow.Ordinary

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth Support

def attach (i : Input) (s : Cash) (p : Population) (e : Edge) : Population :=
  {p with
    rows := update i.vertices (account i (merge i s (pair e) 0)) (cast i s (pair e)) p.rows
    edges := e :: p.edges}

def ordinary (i : Input) (s : Cash) (p : Population) (z : Alarm) :=
  let q := wait i s z.time p
  match z.item with
  | .payer _ => q
  | .edge e => attach i (spend s z.time) q e

def evolve (i : Input) (s : State Population) : Event → Population
  | .ordinary z => ordinary i s.budget.cash s.data z
  | .extra o => purchase i s.budget.cash s.data o

variable {i : Input} {s shadow : Cash} {p : Population} {a : Budget} {z : Alarm}
  {e : Edge} {bs : List Band}

theorem Chain.ordinary (ch : Chain i s shadow bs) (reg : Regular i s) (E : Set) :
    Chain i (merge i s E 0) shadow bs :=
  ⟨ch.regular,ch.pos,ch.forward,fun x hx => (ch.past x hx).trans (reg.to_merge E 0),
    ch.joins,ch.follows.trans (reg.to_merge E 0)⟩

theorem Coherent.attach (h : Coherent i a shadow p) (ok : Regular i a.cash) (he : e ∈ i.G.edges) :
    let q := PrizeFlow.attach i a.cash p e
    Coherent i (a.add i (pair e) explicit.beta 0) shadow q ∧
      ∀ y ∈ q.rows, ∃ w ∈ p.rows, y.item.frames = w.item.frames ∧
        y.item.reps ⊆ w.item.reps ∧ y.item.prior = w.item.prior := by
  intro q
  let E := pair e
  let s := merge i a.cash E 0
  let funds := frozen i a.cash E 0
  have valid := valid_pair he
  have laws : ∀ w ∈ p.rows, Law (cast i a.cash E w.item) :=
    fun w hw => (cast_spec (h.aligned _ hw) valid).1
  obtain ⟨_,len,survive,_⟩ := update_spec i.vertices (account i s) h.law laws
  have each (y : Weight Row) (hy : y ∈ q.rows) : Aligned i s p.bands y.item ∧
      ∃ w ∈ p.rows, y.item.frames = w.item.frames ∧ y.item.reps ⊆ w.item.reps ∧
        y.item.prior = w.item.prior := by
    obtain ⟨w,hw,c,hc,eq⟩ := survive _ hy
    obtain ⟨aligned,facts⟩ := (cast_spec (h.aligned _ hw) valid).2.1 c hc
    rw [eq]
    exact ⟨aligned,_,hw,facts⟩
  refine ⟨?_,fun y hy => (each y hy).2⟩
  have same : (a.add i E explicit.beta 0).cash = s := by
    simp [Budget.add,s,Rat.mul_zero]
  refine ⟨by rw [same];exact h.chain.ordinary ok E,?_,?_,?_⟩
  · rw [Input.vertices,List.length_range] at len;exact len
  · rw [same];exact fun _ hy => (each _ hy).1
  · intro us nd sub
    have step := (h.books us nd sub).branch i.vertices (account i s) laws sub funds 0
      (by
        intro w hw
        have le := (cast_spec (h.aligned w hw) valid).2.2 us nd
        simp only [Rat.mul_zero,Rat.zero_add]
        exact le)
    change Book explicit _ (a.locked + frozen i a.cash E (explicit.beta*0))
      ((a.add i E explicit.beta 0).drops us) _ _
    rw [same,Budget.drops_add,Rat.mul_zero]
    simp only [ite_self,Rat.zero_add,Rat.add_zero] at step ⊢
    exact step

theorem Coherent.ordinary (h : Coherent i a shadow p) (ok : Regular i a.cash)
    (cap : Bounded i a.trace) (ev : next i a = some z) :
    Coherent i (act i a z explicit.beta) shadow (PrizeFlow.ordinary i a.cash p z) ∧
    ∀ y ∈ (PrizeFlow.ordinary i a.cash p z).rows, ∃ w ∈ p.rows,
      let r := pass i a.cash z.time w.item
      y.item.frames = r.frames ∧ y.item.reps ⊆ r.reps ∧ y.item.prior = r.prior := by
  have dt := affordable ev cap
  have advanced := h.waiting ok dt
  rw [act,PrizeFlow.ordinary]
  cases item : z.item with
  | payer _ =>
    refine ⟨advanced,?_⟩
    intro y hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    exact ⟨w,hw,rfl,List.Subset.refl _,rfl⟩
  | edge e =>
    have mem := (edge_hit ev cap item).1
    obtain ⟨new,link⟩ := advanced.attach (ok.spend dt) mem
    refine ⟨new,?_⟩
    intro y hy
    obtain ⟨w,hw,facts⟩ := link _ hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    exact ⟨_,hu,facts⟩

end KMST.PrizeFlow
