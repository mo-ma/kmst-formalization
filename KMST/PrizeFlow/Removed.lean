import KMST.PrizeFlow.Settled
import KMST.Closure.Least

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth

def removed (i : Input) (p : Population) :=
  (permissions i p).filter (fun c => !(trim i p).vertices.any c.side)

variable {i : Input} {a : Budget} {p : Population} {s t shadow : Cash}
  {x y : Band} {bs : List Band} {c d : Site} {v : Nat} {o : Offer}

theorem direction (order : bs.Pairwise (fun x y => Coarser x.part y.part))
    (hx : x ∈ bs) (hy : y ∈ bs) : Coarser x.part y.part ∨ Coarser y.part x.part := by
  induction bs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp hx with rfl|hx' <;> rcases List.mem_cons.mp hy with rfl|hy'
    · exact .inl (.refl _)
    · exact .inl (head _ hy')
    · exact .inr (head _ hx')
    · exact ih tail hx' hy'

theorem Coarser.compat (h : Coarser s t) (u v : Nat) :
    Closure.Compatible (cell s u).side (cell t v).side := by
  by_cases same : t.color u = t.color v
  · exact .inl (fun _ hv => beq_iff_eq.mpr ((h _ _ (eq_of_beq hv)).trans same))
  · exact .inr (.inr (fun w hw hit =>
      same ((h w u (eq_of_beq hw)).symm.trans (eq_of_beq hit))))

theorem Chain.laminar (ch : Chain i a.cash shadow p.bands) :
    Closure.Laminar (permissions i p) := by
  intro c hc d hd
  obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨y,hy,hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hd
  rcases direction ch.forward hx hy with h|h
  · exact h.compat _ _
  · exact (h.compat _ _).symm

theorem removed_iff : c ∈ removed i p ↔
    c ∈ permissions i p ∧ Closure.Avoids c (trim i p).vertices := by
  simp [removed,Closure.Avoids,List.any_eq_false]

theorem Record.off (h : Record i a p) (done : Complete i a.cash)
    (hv : v ∈ i.vertices) : Closure.cup (removed i p) v = true ↔ v ∉ (trim i p).vertices := by
  rw [Closure.cup_iff]
  constructor
  · rintro ⟨c,hc,hit⟩ inR
    rw [(removed_iff.mp hc).2 _ inR] at hit
    contradiction
  · intro out
    obtain ⟨c,hc,hit,away⟩ := (h.pruning done).omitted _ hv out
    exact ⟨c,removed_iff.mpr ⟨hc,away⟩,hit⟩

theorem Record.same_deal (h : Record i a p) (ho : o ∈ p.deals)
    (hc : c ∈ permissions i p) (hv : v ∈ o.endpoints.nodes) :
    c.side o.endpoints.seed = c.side v := by
  obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨_,_,_,gen,_⟩ := h.snap _ hx
  have fixed : ConstantOn x.part (cell x.part u).side := by intro m n eq;simp [cell,eq]
  apply flat_star.mp _ v hv
  exact fun e he => (gen _).mp fixed _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨o,ho,he⟩))

theorem Record.unsplit (h : Record i a p) (done : Complete i a.cash) (ho : o ∈ p.deals)
    (hv : v ∈ o.endpoints.nodes) :
    v ∈ (trim i p).vertices ↔ o.endpoints.seed ∈ (trim i p).vertices := by
  have valid := (h.good o ho).1
  suffices v ∉ (trim i p).vertices ↔ o.endpoints.seed ∉ (trim i p).vertices by grind
  rw [← h.off done (valid hv),← h.off done (valid List.mem_cons_self),
    Closure.cup_iff,Closure.cup_iff]
  constructor
  · rintro ⟨c,hc,yes⟩
    exact ⟨c,hc,(h.same_deal ho (removed_iff.mp hc).1 hv).trans yes⟩
  · rintro ⟨c,hc,yes⟩
    exact ⟨c,hc,(h.same_deal ho (removed_iff.mp hc).1 hv).symm.trans yes⟩

end KMST.PrizeFlow
