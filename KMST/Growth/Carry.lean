import KMST.Growth.Pricing

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Transport between prices for two executions. We count an edge of
the minimal connector once and each remaining edge twice. This avoids
synchronizing the runs, even across ties. -/
namespace KMST.Growth

variable {i : Input} {O X : List Nat} {es P Q : List Edge}

private theorem paid_boundary (tree : Builds i.G O es) (fixed : i.fixed ⊆ O)
    (splitEdges : es.Perm (P ++ Q)) (minimal : Minimal i.root (terminals i O X) P)
    (s : Site) (paid : mandatory i s = false) (hit : meets i O s = true) :
    (if survives i O X s then 2 else 1) ≤ boundary s P + 2 * boundary s Q := by
  obtain ⟨hn,ho⟩ := Bool.and_eq_true_iff.mp hit
  have hr : s.side i.root = false := by simpa [nonroot] using hn
  obtain ⟨v,hv,inside⟩ := List.any_eq_true.mp ho
  obtain ⟨e,he,cut⟩ := tree.crossing (S := s.side) (y := i.root) hv (fixed (by simp [Input.fixed]))
    (by rw [inside,hr]; decide)
  rcases List.mem_append.mp (splitEdges.subset he) with hp | hq
  · have one : 0 < boundary s P := boundary_pos.mpr ⟨e,hp,cut⟩
    split
    · next keep =>
      have miss : X.any s.side = false := by
        simpa [survives,hit,discount,paid] using keep
      have two := minimal.twice (s := s) (by
        intro w hw
        rw [hr]
        have excluded : ¬s.side w = true := by
          intro yes
          rcases hw with fixedW | ⟨_,hx⟩
          · have h : mandatory i s = true := List.any_eq_true.mpr ⟨w,fixedW,yes⟩
            rw [paid] at h; contradiction
          · have h : X.any s.side = true := List.any_eq_true.mpr ⟨w,hx,yes⟩
            rw [miss] at h; contradiction
        simpa using excluded) one
      omega
    · omega
  · have one : 0 < boundary s Q := boundary_pos.mpr ⟨e,hq,cut⟩
    split <;> omega

def optional (i : Input) : Test := fun s => !mandatory i s

private theorem pointwise (tree : Builds i.G O es) (fixed : i.fixed ⊆ O)
    (splitEdges : es.Perm (P ++ Q)) (minimal : Minimal i.root (terminals i O X) P)
    (s : Site) {a : Rat} (pos : 0 ≤ a) :
    (if meets i O s then a else 0) + (if survives i O X s then a else 0) ≤
      2 * (if meets i i.fixed s then a else 0) +
      (if optional i s then (boundary s P : Rat) * a else 0) +
      2 * (if optional i s then (boundary s Q : Rat) * a else 0) := by
  have survive : survives i O X s = true → meets i O s = true :=
    fun h => (Bool.and_eq_true_iff.mp h).1
  have m : meets i i.fixed s = (nonroot i s && mandatory i s) := rfl
  have nr : meets i O s = true → nonroot i s = true := fun h => (Bool.and_eq_true_iff.mp h).1
  unfold optional
  rw [m]
  cases hm : mandatory i s with
  | true =>
    cases hh : meets i O s <;> cases hk : survives i O X s <;> simp_all <;> grind
  | false =>
    cases hh : meets i O s with
    | false =>
      have hk : survives i O X s = false := by grind
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := boundary s P)) pos
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := boundary s Q)) pos
      simp [hk]; grind
    | true =>
      have hb := paid_boundary tree fixed splitEdges minimal s hm hh
      have scaled := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hb) pos
      cases hk : survives i O X s <;> simp [hk] at scaled ⊢ <;> grind

theorem incidence (tree : Builds i.G O es) (fixed : i.fixed ⊆ O)
    (splitEdges : es.Perm (P ++ Q)) (minimal : Minimal i.root (terminals i O X) P)
    {t : Trace} (nt : Nonneg t) :
    mass t (meets i O) + mass t (survives i O X) ≤
      2 * mass t (meets i i.fixed) + load t (optional i) P + 2 * load t (optional i) Q := by
  induction t with
  | nil => rw [load_nil,load_nil]; simp only [mass,total]; grind
  | cons x t ih =>
    obtain ⟨s,a⟩ := x
    obtain ⟨pos,ht⟩ := List.forall_mem_cons.mp nt
    have h := pointwise tree fixed splitEdges minimal s (a := a) pos
    have := ih ht
    rw [mass_cons,mass_cons,mass_cons,load_cons,load_cons]
    grind

theorem capacity (tree : Builds i.G O es) (fixed : i.fixed ⊆ O)
    (sk : Skeleton i es) (splitEdges : es.Perm (P ++ Q))
    (minimal : Minimal i.root (terminals i O X) P) :
    mass (run i).trace (meets i O) + mass (run i).trace (survives i O X) ≤
      total Edge.weight P + 2 * total Edge.weight Q := by
  have d := (run_spec i).1.dual
  have ht := incidence tree fixed splitEdges minimal d.positive
  have hm := sk.charge (fun v hv => List.mem_range.mpr (tree.valid _ (fixed hv)))
  rw [load_perm splitEdges,load_append] at hm
  have sub : P ++ Q ⊆ i.G.oriented := fun _ hx => tree.in_graph (splitEdges.symm.subset hx)
  have hp := load_cap d (mandatory i) (es := P) (fun _ hx => sub (List.mem_append_left _ hx))
  have hq := load_cap d (mandatory i) (es := Q) (fun _ hx => sub (List.mem_append_right _ hx))
  have hn := load_nonneg d.positive (mandatory i) Q
  unfold optional at ht
  grind

/-- The transport inequality in §7.2 for actual fixed-price growth traces. The
skeleton is the branch-vertex hypothesis, independent of both traces. -/
theorem transport {k : Nat} {opt : Tree} (tree : Feasible i.G k opt)
    (fixed : i.fixed ⊆ opt.vertices) (sk : Skeleton i opt.edges) (X : List Nat)
    {mu : Rat} (hm : 0 ≤ mu) (order : mu ≤ i.price) :
    let late := (run i).trace
    let early := (run (reprice i mu hm)).trace
    let L := lower i late k
    L - mass late (discount i X) ≤ opt.cost + (opt.cost - L) - mass early (assigned i X) := by
  have paths : Connects i.root (terminals i opt.vertices X) opt.edges := by
    intro f agree v hv
    have mem : v ∈ opt.vertices := by
      rcases hv with hv | hv
      · exact fixed hv
      · exact hv.1
    exact tree.tree.same_side agree v mem i.root (fixed (by simp [Input.fixed]))
  obtain ⟨P,Q,perm,minimal⟩ := thin paths
  have input : P ⊆ i.G.oriented := fun _ h =>
    tree.tree.in_graph (perm.symm.subset (List.mem_append_left _ h))
  have first : mass (run (reprice i mu hm)).trace (assigned i X) ≤
      total Edge.weight P + mu * ((extra i opt.vertices X).length : Rat) :=
    early_bound (i := reprice i mu hm) (O := opt.vertices) (X := X)
      (run_spec _).1.dual fixed minimal.1 input
  have later := late_bound (run_spec i).1.dual X fixed tree.tree.valid tree.tree.distinct
  rw [tree.quota] at later
  have price := Rat.mul_le_mul_of_nonneg_right order
    (Rat.natCast_nonneg (a := (extra i opt.vertices X).length))
  have cap := capacity tree.tree fixed sk perm minimal
  have low := run_lower (i := i) tree fixed
  have cost : opt.cost = total Edge.weight P + total Edge.weight Q :=
    (total_perm Edge.weight perm).trans (total_append _ _ _)
  dsimp only
  grind

end KMST.Growth
