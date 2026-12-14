import KMST.Augment.Compare

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Outside the augmented compulsory components the two active
partitions and their selected payers coincide. -/
namespace KMST.Augment
open Growth Flow

variable {i j : Input} {t u : Trace} {X : List Nat} {v : Nat}
  {ss zs : List Site} {d a : Rat} {c b : Site}

theorem Burst.transport (l : Burst i t ss d) (hc : c ∈ ss)
    {S : Nat → Bool} (cl : Closed i t S) (cv : c.side v = true) (hit : S v = true) :
    ∀ w, c.side w = true → S w = true :=
  fun w hw => (l.joined _ hc _ cl w hw).trans ((l.joined _ hc _ cl _ cv).symm.trans hit)

theorem Burst.away (r : Burst j u zs a) (hb : b ∈ zs) (bv : b.side v = true)
    (fr : Free j u v) : ∀ w ∈ j.fixed, b.side w = false := by
  obtain ⟨P,cl,hit,no⟩ := fr
  intro w hw
  exact Bool.eq_false_iff.mpr (fun yes => by
    have := r.transport hb cl bv hit _ yes
    rw [no _ hw] at this;contradiction)

theorem Dominates.inside (dom : Dominates i j t u) (h : Extension i j X)
    (l : Burst i t ss d) (r : Burst j u zs a)
    (hc : c ∈ ss) (hb : b ∈ zs) (cv : c.side v = true) (bv : b.side v = true) :
    ∀ w, c.side w = true → b.side w = true :=
  l.transport hc (dom.closed h (r.sealed r.pos hb)) cv bv

theorem Dominates.matches (dom : Dominates i j t u) (h : Extension i j X)
    (l : Burst i t ss d) (r : Burst j u zs a) (fr : Free j u v)
    (hc : c ∈ ss) (hb : b ∈ zs) (cv : c.side v = true) (bv : b.side v = true) : c = b := by
  have closed := r.sealed r.pos hb
  have no := r.away hb bv fr
  have cl := dom.liftClosed h closed no (l.sealed l.pos hc)
  have back := r.transport hb cl bv (Bool.and_eq_true_iff.mpr ⟨bv,cv⟩)
  have side : c.side = b.side := by
    funext w
    exact Bool.eq_iff_iff.mpr ⟨dom.inside h l r hc hb cv bv w,
      fun yes => (Bool.and_eq_true_iff.mp (back w yes)).2⟩
  have sel : select i t c.side = select j u b.side := by
    rw [side,select,select,h.order]
    apply Param.find_congr
    intro w hw
    by_cases yes : b.side w = true
    · have valid : w ∈ i.vertices := by
        rcases List.mem_cons.mp hw with rfl|hw
        · exact List.mem_range.mpr i.validRoot
        rcases List.mem_append.mp hw with m|m
        · exact (List.mem_filter.mp m).1
        · exact m
      have eq := dom.same w valid ⟨_,closed,yes,no⟩
      rw [h.fixed,h.price,eq.2]
    · simp [yes]
  rw [selection (l.first _ hc) (l.source l.pos hc),
    selection (r.first _ hb) (r.source r.pos hb)] at sel
  have own := Option.some.inj sel
  cases c;cases b;congr

theorem Dominates.ordinary (dom : Dominates i j t u) (h : Extension i j X)
    (l : Burst i t ss d) (r : Burst j u zs a) (fr : Free j u v)
    (hc : c ∈ ss) (cv : c.side v = true) : c ∈ zs := by
  have free : Free j u c.owner := by
    obtain ⟨P,cl,hit,no⟩ := fr
    exact ⟨P,cl,(l.joined _ hc _ (dom.closed h cl) _ cv).symm.trans hit,no⟩
  have valid := l.index _ hc
  have avail := (dom.available h valid free).mp (l.source l.pos hc)
  obtain ⟨b,hb,meet⟩ := r.cover c.owner (h.vertices.symm ▸ valid) avail
  exact (dom.matches h l r free hc hb c.own meet).symm ▸ hb

theorem Dominates.augmented (dom : Dominates i j t u) (h : Extension i j X)
    (l : Burst i t ss d) (r : Burst j u zs a) (fr : Free j u v)
    (hb : b ∈ zs) (bv : b.side v = true) : b ∈ ss := by
  have free : Free j u b.owner := ⟨_,r.sealed r.pos hb,b.own,r.away hb bv fr⟩
  have valid : b.owner ∈ i.vertices := h.vertices ▸ r.index _ hb
  have avail := (dom.available h valid free).mpr (r.source r.pos hb)
  obtain ⟨c,hc,meet⟩ := l.cover b.owner valid avail
  exact dom.matches h l r free hc hb meet b.own ▸ hc

theorem Burst.missing (r : Burst j u zs a) (valid : j.fixed ⊆ j.vertices)
    (absent : ∀ c ∈ zs, c.side v = false) : Free j u v := by
  let P := fun w => !(zs.any (fun c => c.side w))
  have cl : Closed j u P := by
    intro e he reach
    have eq : zs.any (fun c => c.side e.u) = zs.any (fun c => c.side e.v) := by
      rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
      exact ⟨fun ⟨c,hc,hit⟩ => ⟨c,hc,(r.sealed r.pos hc _ he reach).symm.trans hit⟩,
        fun ⟨c,hc,hit⟩ => ⟨c,hc,(r.sealed r.pos hc _ he reach).trans hit⟩⟩
    simp only [P,eq]
  refine ⟨P,cl,?_,?_⟩
  · have f : zs.any (fun c => c.side v) = false :=
      List.any_eq_false.mpr (fun c hc yes => by rw [absent c hc] at yes;contradiction)
    simp [P,f]
  · intro w hw
    have yes : zs.any (fun c => c.side w) = true :=
      List.any_eq_true.mpr (r.cover _ (valid hw) (Or.inl hw))
    simp [P,yes]

end KMST.Augment
