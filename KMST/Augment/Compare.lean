import KMST.Flow.Transfer
import KMST.Growth.Rates

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Synchronization invariant for growth with extra compulsory edges.
Free vertices are those on a closed side avoiding all compulsory vertices.
Only their individual payments and heights have to agree. -/
namespace KMST.Augment
open Growth Flow

structure Extension (i j : Input) (X : List Nat) : Prop where
  size : j.G.n = i.G.n
  root : j.root = i.root
  fixed : j.fixed = i.fixed
  price : j.price = i.price
  valid : i.fixed ⊆ i.vertices
  old : i.G.edges ⊆ j.G.edges
  extra : ∀ e ∈ j.G.edges, e ∉ i.G.edges → e.u ∈ j.fixed ∨ e.v ∈ j.fixed
  links : ∀ v ∈ X, v ∉ j.fixed → ∃ e ∈ j.G.edges, e.u = v ∧ e.v ∈ j.fixed ∧ e.weight = 0

def Free (j : Input) (u : Trace) (v : Nat) :=
  ∃ S, Closed j u S ∧ S v = true ∧ ∀ w ∈ j.fixed, S w = false

structure Dominates (i j : Input) (t u : Trace) : Prop where
  nonneg : ∀ v ∈ i.vertices, 0 ≤ height t v
  le : ∀ v ∈ i.vertices, height t v ≤ height u v
  same : ∀ v ∈ i.vertices, Free j u v →
    height t v = height u v ∧ mass t (owner i v) = mass u (owner j v)

structure Burst (i : Input) (t : Trace) (ss : List Site) (d : Rat) : Prop extends Block i t ss d where
  pos : 0 < d

variable {i j : Input} {t u t' u' : Trace} {X : List Nat} {v : Nat}
  {S : Nat → Bool} {ss zs : List Site} {d a : Rat} {c b : Site}

theorem Extension.vertices (h : Extension i j X) : j.vertices = i.vertices := by
  rw [Input.vertices,Input.vertices,h.size]

theorem Extension.order (h : Extension i j X) : priority j = priority i := by
  rw [priority,priority,h.vertices,h.fixed,h.root]

theorem Free.before (fr : Free j (extend u zs a) v) (nn : 0 ≤ a) : Free j u v := by
  obtain ⟨S,cl,hit,no⟩ := fr
  exact ⟨_,closed_before _ _ nn cl,hit,no⟩

theorem Dominates.change (dom : Dominates i j t u) (lt : Equal t t') (rt : Equal u u') :
    Dominates i j t' u' := by
  constructor
  · intro v hv;rw [height,← lt];exact dom.nonneg _ hv
  · intro v hv;rw [height,height,← lt,← rt];exact dom.le _ hv
  · rintro v hv ⟨S,cl,hit,no⟩
    rw [height,height,← lt,← lt,← rt,← rt]
    exact dom.same v hv ⟨_,(rt.closed _ _).mpr cl,hit,no⟩

theorem Dominates.closed (dom : Dominates i j t u) (h : Extension i j X)
    (cl : Closed j u S) : Closed i t S := by
  intro e he reach
  obtain ⟨hu,hv⟩ := i.G.endpoints _ he
  apply cl _ (h.old he)
  have := dom.le _ (List.mem_range.mpr hu)
  have := dom.le _ (List.mem_range.mpr hv)
  unfold heightSum at *
  grind

theorem Dominates.liftClosed (dom : Dominates i j t u) (h : Extension i j X)
    (cl : Closed j u S) (away : ∀ w ∈ j.fixed, S w = false)
    {P : Nat → Bool} (old : Closed i t P) : Closed j u (fun v => S v && P v) := by
  intro e he reach
  have same := cl e he reach
  by_cases yes : S e.u = true
  · have hit := same.symm.trans yes
    have prev : e ∈ i.G.edges := by
      apply Classical.byContradiction;intro no
      rcases h.extra e he no with hu|hv
      · rw [away e.u hu] at yes;contradiction
      · rw [away e.v hv] at hit;contradiction
    obtain ⟨a,b⟩ := i.G.endpoints _ prev
    have left := (dom.same _ (List.mem_range.mpr a) ⟨_,cl,yes,away⟩).1
    have right := (dom.same _ (List.mem_range.mpr b) ⟨_,cl,hit,away⟩).1
    have eq := old _ prev (by rw [heightSum,left,right];exact reach)
    simp only [eq,same]
  · simp [← same,yes]

theorem Dominates.available (dom : Dominates i j t u) (h : Extension i j X)
    (hv : v ∈ i.vertices) (fr : Free j u v) :
    Available i t v ↔ Available j u v := by
  rw [Available,Available,h.fixed,h.price,(dom.same _ hv fr).2]

theorem Dominates.noLink (dom : Dominates i j t u) (h : Extension i j X)
    (fr : Free j u v) : v ∉ X := by
  obtain ⟨P,cl,yes,no⟩ := fr
  intro hv
  have away : v ∉ j.fixed := by intro fixed;rw [no _ fixed] at yes;contradiction
  obtain ⟨e,he,eq,mem,zero⟩ := h.links v hv away
  obtain ⟨hu,hw⟩ := j.G.endpoints _ he
  rw [h.size] at hu hw
  have nn (v : Nat) (hv : v < i.G.n) : 0 ≤ height u v :=
    Rat.le_trans (dom.nonneg _ (List.mem_range.mpr hv)) (dom.le _ (List.mem_range.mpr hv))
  have reach : e.weight ≤ heightSum u e := by
    rw [zero,heightSum];have := nn _ hu;have := nn _ hw;grind
  have same := cl _ he reach
  rw [eq,yes,no _ mem] at same;contradiction

theorem Burst.unique (l : Burst i t ss d) (hc : c ∈ ss) (hb : b ∈ ss)
    (cv : c.side v = true) (bv : b.side v = true) : c = b := by
  have fwd := l.joined c hc _ (l.sealed l.pos hb)
  have rev := l.joined b hb _ (l.sealed l.pos hc)
  have bc := (fwd v cv).symm.trans bv
  have cb := (rev v bv).symm.trans cv
  have eq : c.side = b.side := by
    funext w
    exact Bool.eq_iff_iff.mpr
      ⟨fun hit => (fwd _ hit).trans bc,fun hit => (rev _ hit).trans cb⟩
  have left := selection (l.first c hc) (l.source l.pos hc)
  have right := selection (l.first b hb) (l.source l.pos hb)
  rw [eq,right] at left
  have := Option.some.inj left
  cases b;cases c;congr <;> grind

end KMST.Augment
