import KMST.Bridge.Imbalance

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Each distinguished vertex uses a single short edge to a compulsory
vertex. When the last insertion witnesses an exposed payer, both endpoints
are active and distinct, so this edge absorbs the factor two as well. -/
namespace KMST.Bridge
open Growth Closure

def Link (i : Input) (v : Nat) (e : Edge) :=
  e ∈ i.G.edges ∧ e.u = v ∧ e.v ∈ i.fixed

def leak (i : Input) (t : Tree) : Test :=
  fun c => meets i t.vertices c && decide (c.owner ∉ t.vertices)

variable {i j : Input} {D : List Site} {s : State} {t : Tree} {r v : Nat} {e : Edge}

theorem leak_split (i : Input) (t : Tree) (ss : List Site) :
    rate ss (meets i t.vertices) = rate ss (assigned i t.vertices) + rate ss (leak i t) := by
  have eq (c : Site) : bit (meets i t.vertices c) =
      bit (assigned i t.vertices c) + bit (leak i t c) := by
    by_cases h : c.owner ∈ t.vertices
    · have hit := List.any_eq_true.mpr ⟨_,h,c.own⟩
      simp [assigned,leak,meets,h,hit,bit,Rat.add_zero]
    · simp [assigned,leak,h,bit,Rat.zero_add]
  exact (total_congr (xs := ss) (fun c _ => eq c)).trans (total_add _ _ _)

theorem Layer.endpoint (l : Layer i j D s) (edge : Link i v e) :
    rate (batch j s) (contains e.v) = 1 := by
  apply one_rate
  · exact List.mem_range.mpr (by rw [l.graph];exact (i.G.endpoints _ edge.1).2)
  · rw [l.fixed];exact edge.2.2

theorem vertex_idle (j : Input) (s : State) (v : Nat) :
    bit (idle j s v) + rate (batch j s) (contains v) = 1 := by
  rw [vertex_rate]
  by_cases h : s.color v ∈ activeIds j s <;> simp [idle,bit,h,Rat.zero_add,Rat.add_zero]

theorem Layer.same (l : Layer i j D s) (edge : Link i v e)
    (eq : s.color e.u = s.color e.v) : bit (idle j s v) = 0 := by
  have pos := l.endpoint edge
  rw [vertex_rate,← eq,edge.2.1] at pos
  have sum := vertex_idle j s v
  rw [vertex_rate] at sum
  grind

theorem Layer.link (l : Layer i j D s) (edge : Link i v e) :
    bit (idle j s v) ≤ rate (batch j s) (crosses e) := by
  by_cases eq : s.color e.u = s.color e.v
  · rw [l.same edge eq];exact rate_nonneg _ _
  rw [edge_rate _ _ eq,l.endpoint edge,edge.2.1]
  have := vertex_idle j s v
  have := rate_nonneg (batch j s) (contains v)
  grind

theorem Layer.escapes (l : Layer i j D s) (fr : Frame i D t r v) {c : Site}
    (hc : c ∈ batch j s) (hit : leak i t c = true) : c.side v = true ∧ c.owner ∉ i.fixed := by
  obtain ⟨meets,miss⟩ := Bool.and_eq_true_iff.mp hit
  have no : c.owner ∉ t.vertices := of_decide_eq_true miss
  have yes : Hits c t.vertices := List.any_eq_true.mp (Bool.and_eq_true_iff.mp meets).2
  exact ⟨fr.conflict _ (l.live hc) yes no,fun mem => no (fr.fixed mem)⟩

theorem Layer.double (l : Layer i j D s) (fr : Frame i D t r v) (edge : Link i v e) :
    bit (idle j s v) + 2 * rate (batch j s) (leak i t) ≤ rate (batch j s) (crosses e) := by
  by_cases eq : s.color e.u = s.color e.v
  · have zero : rate (batch j s) (leak i t) = 0 := by
      apply rate_zero
      intro c hc
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨yes,opt⟩ := l.escapes fr hc hit
      have endHit : c.side e.v = true := by
        rw [← edge.2.1,(site_info hc).2.2,eq] at yes
        rw [(site_info hc).2.2];exact yes
      have mem : e.v ∈ j.vertices := List.mem_range.mpr (by
        rw [l.graph];exact (i.G.endpoints e edge.1).2)
      apply opt
      rw [← l.fixed]
      exact priority_fixed hc (l.fixed.symm ▸ edge.2.2) mem endHit
    rw [zero];have := l.link edge;grind
  have le : rate (batch j s) (leak i t) ≤ rate (batch j s) (contains v) := by
    rw [rate_eq,rate_eq]
    exact Rat.natCast_le_natCast.mpr (count_mono fun _ hc hit => (l.escapes fr hc hit).1)
  rw [edge_rate _ _ eq,l.endpoint edge,edge.2.1]
  have := vertex_idle j s v
  grind

theorem Layer.identity (l : Layer i j D s) (fr : Frame i D t r v) :
    degreeRate (batch j s) t.edges + imbalanceAt t (idle j s) =
      2 * rate (batch j s) (meets i t.vertices) := by
  have root := fr.fixed (show i.root ∈ i.fixed from List.mem_cons_self)
  have eq (w : Nat) (hw : w ∈ leaders j s) : (boundary (site s w) t.edges : Rat) =
      imbalanceAt t (part s (s.color w)) +
      2 * (bit (meets i t.vertices (site s w)) + bit (contains i.root (site s w))) := by
    have hc : site s w ∈ batch j s := List.mem_map.mpr ⟨_,hw,rfl⟩
    have id := degree_identity fr.tree (fr.joined _ (l.live hc))
    change (degree (site s w).side t.edges : Rat) = _
    rw [id]
    have val : bit (t.vertices.any (site s w).side) =
        bit (meets i t.vertices (site s w)) + bit (contains i.root (site s w)) := by
      cases hr : (site s w).side i.root with
      | true =>
        have hit : t.vertices.any (site s w).side = true := List.any_eq_true.mpr ⟨_,root,hr⟩
        simp [meets,nonroot,contains,bit,hr,hit,Rat.zero_add]
      | false => simp [meets,nonroot,contains,bit,hr,Rat.add_zero]
    rw [val];rfl
  have one : rate (batch j s) (contains i.root) = 1 := by
    rw [← l.root]
    exact one_rate s (List.mem_range.mpr j.validRoot) List.mem_cons_self
  have sum := l.sum fr
  have id : degreeRate (batch j s) t.edges =
      total (fun a => imbalanceAt t (part s a)) (activeIds j s) +
        2 * (rate (batch j s) (meets i t.vertices) + 1) := by
    rw [← one]
    unfold degreeRate batch activeIds rate
    simp only [total_map]
    rw [total_congr eq,total_add,total_mul,total_add];rfl
  grind

end KMST.Bridge
