import KMST.PrizeFlow.Shift

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth

def dues (p : Population) (us : List Nat) :=
  total (fun o => if o.endpoints.seed ∈ us then o.drop else 0) p.deals

def net (i : Input) (p : Population) (us : List Nat) :=
  total (prize i) us - (1 - explicit.beta) * dues p us

structure Balance (i : Input) (a : Budget) (p : Population) : Prop where
  bounds : Closed a.cash i.vertices
  tally : ∀ us, Closed a.cash us →
    a.drops us = dues p us ∧
    mass a.trace (meets i us) = integrate i p.bands (meets i us) + dues p us

variable {i : Input} {p : Population} {a : Budget} {s : Cash} {us : List Nat}
  {b : Rat} {E : Set} {z : Alarm} {o : Offer} {t : State Population}

theorem Closed.after (cl : Closed s i.vertices) (reg : Regular i s) (valid : E.valid i) :
    Closed (merge i s E b) i.vertices := by
  intro u v eq hv
  rcases (reg.merged ..).mp eq with eq|⟨yes,_⟩
  · exact cl _ _ eq hv
  obtain ⟨w,hw,eq⟩ := touches_iff.mp yes
  exact cl _ _ eq.symm (valid hw)

theorem Balance.exact (h : Balance i a p) (ok : Budget.Sound i (prize i) explicit.beta a)
    (cl : Closed a.cash us) (nd : us.Nodup) (sub : us ⊆ i.vertices) :
    net i p us = integrate i p.bands (meets i us) + available i a.cash us +
      (if i.root ∈ us then a.locked else 0) := by
  have eq := ok.exactSum _ nd sub cl
  obtain ⟨drops,paid⟩ := h.tally _ cl
  unfold net;grind

theorem Balance.all (h : Balance i a p) (ok : Budget.Sound i (prize i) explicit.beta a)
    (done : Complete i a.cash) :
    net i p i.vertices = integrate i p.bands (meets i i.vertices) + a.locked := by
  have eq := h.exact ok h.bounds List.nodup_range (List.Subset.refl _)
  rw [ok.regular.no_funds done,if_pos (show i.root ∈ i.vertices from List.mem_range.mpr i.validRoot),Rat.add_zero] at eq
  exact eq

theorem Balance.paid (h : Balance i t.budget t.data) (ok : Valid i t)
    (ch : Chain i t.budget.cash t.shadow t.data.bands) (cert : Certified i t o) :
    Balance i (t.budget.add i o.endpoints explicit.beta o.drop)
      (purchase i t.budget.cash t.data o) := by
  have reg := ok.budget.regular
  refine ⟨h.bounds.after reg cert.allowed.1,?_⟩
  intro us cl
  obtain ⟨drops,paid⟩ := h.tally us (cl.previous reg)
  have price := ch.decrease reg cert.allowed.1 cert.active cl
  have eq : dues (purchase i t.budget.cash t.data o) us =
      (if o.endpoints.seed ∈ us then o.drop else 0) + dues t.data us := rfl
  rw [eq]
  constructor
  · change (if overlap t.budget.cash o.endpoints us then o.drop else 0) + t.budget.drops us = _
    simp only [cl.overlap reg,drops]
  · change mass t.budget.trace (meets i us) =
      integrate i (t.data.bands.map (Band.join i o.endpoints)) _ + _
    rw [cert.price];grind

theorem Balance.waited (h : Balance i a p) {d : Rat} (nn : 0 ≤ d) :
    Balance i (a.advance i d) (wait i a.cash d p) := by
  refine ⟨h.bounds,?_⟩
  intro us cl
  obtain ⟨drops,paid⟩ := h.tally us cl
  refine ⟨drops,?_⟩
  change mass (extend a.trace (group i a.cash) d) (meets i us) =
    integrate i (addBand a.cash d p.bands) (meets i us) + dues p us
  rw [mass_extend,paid]
  unfold integrate addBand
  split
  · rw [total_append];simp only [total];grind
  · have eq : d = 0 := by grind
    rw [eq];grind

theorem Balance.ordinary (h : Balance i a p) (reg : Regular i a.cash)
    (cap : Bounded i a.trace) (ev : next i a = some z) :
    Balance i (act i a z explicit.beta) (PrizeFlow.ordinary i a.cash p z) := by
  have paid := affordable ev cap
  have prev := h.waited paid.1
  simp only [act,PrizeFlow.ordinary]
  cases item : z.item with
  | payer _ => exact prev
  | edge e =>
    have mem := (edge_hit ev cap item).1
    refine ⟨prev.bounds.after (reg.spend paid) (valid_pair mem),?_⟩
    intro us cl
    obtain ⟨drops,eq⟩ := prev.tally us (cl.previous (reg.spend paid))
    refine ⟨?_,eq⟩
    change (if overlap (spend a.cash z.time) (pair e) us then (0:Rat) else 0) +
      (a.advance i z.time).drops us = dues (wait i a.cash z.time p) us
    rw [drops];split <;> exact Rat.zero_add _

end KMST.PrizeFlow
