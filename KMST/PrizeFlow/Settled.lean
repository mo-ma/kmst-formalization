import KMST.PrizeFlow.Inside

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth

structure Settled (i : Input) (a : Budget) (p : Population)  : Prop extends Balance i a p where
  saved : ∀ x ∈ p.bands, ∀ c ∈ idle i x.part, Covered i p c

variable {i : Input} {p : Population} {a : Budget} {s : State Population}
  {c : Site} {x : Band} {z : Alarm} {o : Offer} {test : Test} {shadow : Cash}

theorem Covered.waited (h : Covered i p c) (s : Cash) (d : Rat) : Covered i (wait i s d p) c := by
  let us := region i c.side
  change net i p us ≤ integrate i (addBand s d p.bands) (wholly i us)
  unfold addBand
  split
  · rename_i pos
    apply Rat.le_trans (show net i p us ≤ integrate i p.bands (wholly i us) from h)
    rw [integrate,integrate,total_append]
    have nn := Rat.mul_nonneg (show 0 ≤ d by grind) (rate_nonneg (group i s) (wholly i us))
    simp only [total];grind
  · exact h

theorem Settled.waited (h : Settled i a p)
    (ok : Budget.Sound i (prize i) explicit.beta a) (ch : Chain i a.cash shadow p.bands)
    {d : Rat} (nn : 0 ≤ d) : Settled i (a.advance i d) (wait i a.cash d p) := by
  refine ⟨h.toBalance.waited nn,?_⟩
  intro x hx c hc
  apply Covered.waited
  change x ∈ addBand a.cash d p.bands at hx
  unfold addBand at hx
  split at hx
  · rcases List.mem_append.mp hx with old|new
    · exact h.saved _ old _ hc
    obtain rfl := List.mem_singleton.mp new
    exact h.toBalance.new_cover ok ch hc
  · exact h.saved _ hx _ hc

theorem Settled.ordinary (h : Settled i a p)
    (ok : Budget.Sound i (prize i) explicit.beta a) (ch : Chain i a.cash shadow p.bands)
    (cap : Bounded i a.trace) (ev : next i a = some z) :
    Settled i (act i a z explicit.beta) (PrizeFlow.ordinary i a.cash p z) := by
  have prev := h.waited ok ch (affordable ev cap).1
  refine ⟨h.toBalance.ordinary ok.regular cap ev,?_⟩
  simp only [PrizeFlow.ordinary]
  cases z.item <;> exact prev.saved

theorem Covered.payment (h : Covered i s.data c) (cert : Certified i s o)
    (ch : Chain i s.budget.cash s.shadow s.data.bands)
    (away : ∀ u ∈ o.endpoints.nodes, c.side u = false) :
    Covered i (purchase i s.budget.cash s.data o) c := by
  let us := region i c.side
  have miss : ∀ u ∈ o.endpoints.nodes, u ∉ us := by
    intro u hu; simp [us,region,away _ hu]
  have eq : net i (purchase i s.budget.cash s.data o) us = net i s.data us := by
    simp only [net,dues,purchase,total,if_neg (miss _ List.mem_cons_self),Rat.zero_add]
  change net i _ us ≤ integrate i (s.data.bands.map (Band.join i o.endpoints)) (wholly i us)
  rw [eq,integrate,total_map]
  apply Rat.le_trans h
  apply sum_le
  intro x hx
  exact Rat.mul_le_mul_of_nonneg_left
    (rate_wholly (ch.regular _ hx) cert.allowed.1 (cert.active _ hx) miss)
    (by have := ch.pos x hx;grind)

theorem Settled.paid (h : Settled i s.budget s.data) (ok : Valid i s)
    (ch : Chain i s.budget.cash s.shadow s.data.bands) (cert : Certified i s o) :
    Settled i (s.budget.add i o.endpoints explicit.beta o.drop)
      (purchase i s.budget.cash s.data o) := by
  refine ⟨h.toBalance.paid ok ch cert,?_⟩
  intro y hy c hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
  let E := o.endpoints
  let r := x.part
  have reg := ch.regular _ hx
  have off : (merge i r E 0).color v ∉ team i (merge i r E 0) :=
    of_decide_eq_true (List.mem_filter.mp hv).2
  have before : r.color v ∉ team i r := fun yes =>
    off (reg.retro cert.allowed.1 (cert.active _ hx) (.inl yes))
  have miss : hit r E v = false := Bool.eq_false_iff.mpr (fun yes =>
    off (reg.retro cert.allowed.1 (cert.active _ hx) (.inr yes)))
  have saved := h.saved x hx (cell r v) (List.mem_map.mpr
    ⟨v,List.mem_filter.mpr ⟨(List.mem_filter.mp hv).1,decide_eq_true before⟩,rfl⟩)
  have away : ∀ u ∈ E.nodes, (cell r v).side u = false := by
    intro u hu
    exact Bool.eq_false_iff.mpr (fun yes =>
      Bool.false_ne_true (miss.symm.trans (touches_iff.mpr ⟨u,hu,eq_of_beq yes⟩)))
  change Covered i _ (cell (merge i r E 0) v)
  unfold Covered
  rw [reg.side_off miss]
  exact saved.payment cert ch away

theorem settled_end (oracle : Oracle test i) :
    let s := (execute i (strategy test)).1
    Settled i s.budget s.data := by
  have init : Settled i (Budget.beginWith (prize i)) (openRows i) := by
    refine ⟨⟨?_,?_⟩,by simp [openRows]⟩
    · intro u v eq hv
      change u = v at eq
      exact eq ▸ hv
    · intro us _
      exact ⟨rfl,by simp [Budget.beginWith,openRows,mass,integrate,dues,total,Rat.zero_add]⟩
  refine (execute_induction (P := strategy test)
    (R := fun s => Ready test i s ∧ Settled i s.budget s.data) ⟨initial_ready _ _,init⟩ ?_).2
  intro s e ok hs ev
  refine ⟨hs.1.step oracle ok ev,?_⟩
  have sel := selected ev
  cases e with
  | ordinary z => exact hs.2.ordinary ok.budget hs.1.ok.chain ok.cap sel.1
  | extra o =>
    have cert := hs.1.proposal oracle (Option.filter_eq_some_iff.mp sel.1).1
    exact hs.2.paid ok hs.1.ok.chain cert

end KMST.PrizeFlow
