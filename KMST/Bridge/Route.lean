import KMST.Bridge.Integrate

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A route is a list of single-requirement interpolations. We may
traverse it in either direction because the algorithm merely scans
the intervals of attainable sizes. -/
namespace KMST.Bridge
open Growth Closure

def size (F : Tree) (D : List Site) (Z : List Nat) := (close F D Z).vertices.length

def Fits (k : Nat) (p : Gap) := p.small.vertices.length ≤ k ∧ k ≤ p.large.vertices.length
instance (k : Nat) (p : Gap) : Decidable (Fits k p) := by unfold Fits; infer_instance

def Certified (i : Input) (p : Gap) := ∃ r, Context i p r ∧
  ∃ j T, Layers i j p.D T ∧ Flow.Equal T (run i).trace

structure Route (i : Input) (a b : Nat) (ps : List Gap) : Prop where
  cert : ∀ p ∈ ps, Certified i p
  same : ∀ k, (∀ p ∈ ps, ¬ Fits k p) → (a < k ↔ b < k)

structure Base (i : Input) (F : Tree) (H : List Site) : Prop where
  tree : Unordered i.G F
  full : F.vertices = i.vertices
  fixed : i.fixed ⊆ i.vertices
  tight : ∀ e ∈ F.edges, mass (run i).trace (crosses e) = e.weight
  fam : Family F H
  top : whole ∈ H
  live : active i ⊆ H

structure Permitted (i : Input) (H D : List Site) : Prop where
  sub : D ⊆ H
  paid : ∀ d ∈ D, Funded i d
  layers : ∃ j T, Layers i j D T ∧ Flow.Equal T (run i).trace

variable {i : Input} {F : Tree} {H D : List Site} {p : Gap} {ps qs : List Gap}
  {a b c k r z : Nat} {Z : List Nat}

theorem Route.symm (h : Route i a b ps) : Route i b a ps :=
  ⟨h.cert,fun k no => (h.same k no).symm⟩

theorem Route.append (l : Route i a b ps) (r : Route i b c qs) : Route i a c (ps ++ qs) := by
  refine ⟨List.forall_mem_append.mpr ⟨l.cert,r.cert⟩,?_⟩
  intro k no
  obtain ⟨x,y⟩ := List.forall_mem_append.mp no
  exact (l.same k x).trans (r.same k y)

theorem route_eq (eq : a = b) : Route i a b [] :=
  ⟨by simp,fun _ _ => by rw [eq]⟩

theorem Route.end_eq (h : Route i a b ps) (eq : b = c) : Route i a c ps := eq ▸ h

theorem Base.keep (h : Base i F H) : i.fixed ⊆ F.vertices := by rw [h.full];exact h.fixed

theorem Base.perms (h : Base i F H) (pd : Permitted i H D) : Family F D :=
  ⟨h.fam.1.sublist pd.sub,fun _ hd => h.fam.2 _ (pd.sub hd)⟩

theorem Base.one (h : Base i F H) (pd : Permitted i H D) (hz : z ∈ F.vertices)
    (keep : i.fixed ⊆ Z) (extra : Z ⊆ r :: i.fixed) (saved : r ∈ Z) (vr : r ∈ F.vertices) :
    Route i (size F D Z) (size F D (z :: Z)) [⟨F,D,H,Z,z⟩] := by
  have valid := List.Subset.trans extra (List.cons_subset.mpr ⟨vr,h.keep⟩)
  let p : Gap := ⟨F,D,H,Z,z⟩
  have context : Context i p r :=
    ⟨⟨h.tree,h.fam,pd.sub,h.top,valid,List.ne_nil_of_mem saved,hz⟩,h.full,h.tight,keep,
      extra,saved,h.live,pd.paid⟩
  have le : size F D Z ≤ size F D (z :: Z) :=
    length_subset context.valid.left.tree.distinct context.valid.nested
  refine ⟨List.forall_mem_singleton.mpr ⟨_,context,pd.layers⟩,?_⟩
  intro k no
  have skip : ¬(size F D Z ≤ k ∧ k ≤ size F D (z::Z)) := no p List.mem_cons_self
  omega

theorem Base.first (h : Base i F H) (pd : Permitted i H D) (hz : z ∈ F.vertices) :
    Route i (size F D i.fixed) (size F D (z :: i.fixed)) [⟨F,D,H,i.fixed,z⟩] :=
  h.one pd hz (List.Subset.refl _) (by simp) (r := i.root) List.mem_cons_self
    (h.keep List.mem_cons_self)

def choose (k : Nat) (ps : List Gap) : Tree :=
  match ps.find? (fun p => decide (Fits k p)) with
  | none => ⟨[],[]⟩
  | some p => p.output k

theorem Route.choose_spec (h : Route i a b ps) (lo : a < k) (hi : k ≤ b)
    {tol : Rat} (short : Short i tol) :
    let t := choose k ps
    Unordered i.G t ∧ i.fixed ⊆ t.vertices ∧ t.vertices.length = k ∧
      SizeCost (lower i (run i).trace k) tol t.cost := by
  unfold choose
  cases eq : ps.find? (fun p => decide (Fits k p)) with
  | none =>
    have same := h.same k (fun p hp fit => List.find?_eq_none.mp eq p hp (decide_eq_true fit))
    exact False.elim (Nat.not_lt.mpr hi (same.mp lo))
  | some p =>
    have hit := List.find?_some eq
    have fit : Fits k p := of_decide_eq_true hit
    obtain ⟨r,ctx,j,T,ls,agree⟩ := h.cert _ (List.mem_of_find?_eq_some eq)
    obtain ⟨fr,eqn⟩ := ctx.filled fit.1 fit.2
    have bound := interpolate ls agree fr short
    rw [eqn] at bound
    exact ⟨fr.tree,fr.fixed,eqn,bound⟩

end KMST.Bridge
