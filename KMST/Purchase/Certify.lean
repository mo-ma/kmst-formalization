import KMST.Purchase.Off

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Connect concrete split trees, first-hit credits and augmented growth
to the arithmetic of the one-purchase reduction. The prize step supplies
only its rooted comparison inequality. -/
namespace KMST.Purchase
open Growth

def pieces (i : Input) (B : Rat) (H : Tree) := packages i (KMST.h explicit B) (rho explicit B) H

def early (i : Input) (mu : Rat) (nn : 0 ≤ mu) := reprice i mu nn

structure Bought (i : Input) (k : Nat) (B mu : Rat) (O H : Tree) : Prop where
  ready : Metric.Ready i.G k O (rho explicit B) i.root i.required
  complete : Complete i.G
  guess : Guess explicit B O.cost
  pos : 0 < O.cost
  tree : Builds i.G H.vertices H.edges
  nn : 0 ≤ mu
  start : threshold explicit B ≤ First.value (early i mu nn) k
  comparison : H.cost ≤ 2 * ((1-explicit.eta) *
    mass (run (early i mu nn)).trace (assigned i H.vertices) -
    (1-explicit.eta) * mass (run (early i mu nn)).trace (assigned i O.vertices) +
    (1-explicit.kappa)*O.cost)

variable {i : Input} {k : Nat} {B mu a : Rat} {O H : Tree}
  {done : List Parcel} {p : Parcel}

theorem Bought.threshold_pos (h : Bought i k B mu O H) : 0 < KMST.h explicit B := by
  have pos : 0 < B := by
    have := h.pos
    have cap := h.guess.above
    have := h.guess.nonneg
    by_cases zero : B = 0
    · rw [zero,Rat.mul_zero] at cap;grind
    · grind
  exact Rat.mul_pos parameters_valid.etaLo pos

theorem Bought.valid (h : Bought i k B mu O H) : i.fixed ⊆ i.vertices :=
  fun _ hv => List.mem_range.mpr (h.ready.optimal.1.tree.valid _ (h.ready.fixed hv))

theorem Bought.linked (h : Bought i k B mu O H) :
    ∀ p ∈ pieces i B H, Linked i (rho explicit B) H.vertices p :=
  (packages_spec h.tree h.ready.short h.threshold_pos).1

theorem Bought.later (h : Bought i k B mu O H) (order : mu ≤ i.price)
    (enough : threshold explicit B ≤ First.value i k) :
    Nonempty (Later explicit B O.cost (First.value i k) (quotes i (pieces i B H))) := by
  obtain ⟨sk⟩ := h.ready.paths i rfl rfl
  exact ⟨⟨i,mu,h.nn,order,k,O,h.ready.optimal.1,h.ready.fixed,sk,rfl,H.vertices,
    H.cost,h.start,h.comparison,rfl,credits_eq h.tree h.threshold_pos _,
    (packages_spec h.tree h.ready.short h.threshold_pos).2.2.1,enough⟩⟩

theorem Bought.full (h : Bought i k B mu O H) (order : mu ≤ i.price)
    (enough : threshold explicit B ≤ First.value i k) :
    let ps := pieces i B H
    Exit explicit B O.cost (First.value i k) (First.value (enabled i ps) k)
      (total Piece.bill (quotes i ps)) := by
  intro ps
  obtain ⟨a⟩ := h.later order enough
  have links : ∀ p ∈ ps ++ [], Linked i (rho explicit B) H.vertices p := by
    rw [List.append_nil];exact h.linked
  have bound := Augment.lower_bound (network_ext h.complete h.valid links 0)
    h.ready.connected (connected h.ready.connected _ _ _) k
  have cover : ∀ w, w ∈ ps.flatMap Parcel.nodes ↔ w ∈ H.vertices :=
    (packages_spec h.tree h.ready.short h.threshold_pos).2.1
  have same : discount i (ps.flatMap Parcel.nodes) = discount i H.vertices := by
    funext c
    have eq : (ps.flatMap Parcel.nodes).any c.side = H.vertices.any c.side := by
      rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true];simp only [cover]
    rw [discount,discount,eq]
  rw [same,credits_eq h.tree h.threshold_pos (rho explicit B)] at bound
  exact .full a bound Rat.le_refl

theorem Bought.switch (h : Bought i k B mu O H) (order : mu ≤ i.price)
    (atT : First.value i k = threshold explicit B)
    (pref : done ++ [p] <+: sort i (pieces i B H)) (a : Rat) :
    Exit explicit B O.cost (First.value i k) (First.value (network i done [p] a) k)
      (total Piece.bill (quotes i (done ++ [p]))) := by
  obtain ⟨later⟩ := h.later order (by rw [atT];exact Rat.le_refl)
  have links : ∀ x ∈ done ++ [p], Linked i (rho explicit B) H.vertices x :=
    fun _ hx => h.linked _ ((sort_perm _ _).mem_iff.mp (pref.mem hx))
  have bound := Augment.lower_bound (network_ext h.complete h.valid links a)
    h.ready.connected (connected h.ready.connected _ _ _) k
  have credit := prefix_credit h.tree h.threshold_pos ((List.prefix_append _ _).trans pref)
  have ord : quotes i done ++ [p.quote i] <+: Piece.order (quotes i (pieces i B H)) := by
    simpa only [quotes,List.map_append,List.map_cons,List.map_nil] using prefix_quotes i pref
  refine .switching later atT ord ?_ ?_
  · unfold First.value;grind
  · simp only [quotes,List.map_append,List.map_cons,List.map_nil,total_append,total]
    grind

theorem Bought.recover (h : Bought i k B mu O H) {ps : List Parcel} {j : Input} {t : Tree}
    (linked : ∀ p ∈ ps, Linked i (rho explicit B) H.vertices p) (control : Controlled i.G j.G ps)
    (tree : Unordered j.G t) (root : i.root ∈ t.vertices) (cap : k ≤ t.vertices.length)
    (exit : Exit explicit B O.cost (First.value i k) (First.value j k)
      (total Piece.bill (quotes i ps))) (cost : SizeCost (First.value j k) (rho explicit B) t.cost) :
    Feasible i.G k (restore i ps t k) ∧ Witness O.cost (restore i ps t k).cost := by
  have pos : 0 < k := by have := h.ready.optimal.1.tree.count;have := h.ready.optimal.1.quota;omega
  obtain ⟨ft,le⟩ := restore_spec linked control tree root pos cap
  exact ⟨ft,.fromRun h.guess exit cost le⟩

end KMST.Purchase
