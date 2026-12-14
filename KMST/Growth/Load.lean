import KMST.Growth.Connector
import KMST.Growth.Symmetry

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Count edge incidences with multiplicity. The same charge may hit two
edges and each of the two sides of an edge may contribute load. -/
namespace KMST.Growth
variable [funding : Funding]

def load (t : Trace) (p : Test) (es : List Edge) :=
  total (fun e => mass t (fun s => p s && crosses e s)) es

variable {t : Trace} {i : Input} {p : Test}

theorem load_append (t : Trace) (f : Test) (es fs : List Edge) :
    load t f (es ++ fs) = load t f es + load t f fs := total_append _ _ _

theorem load_perm {es fs : List Edge} (h : es.Perm fs) :
    load t p es = load t p fs := total_perm _ h

theorem load_nil (p : Test) (es : List Edge) : load [] p es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold load at *
    rw [total,ih]
    exact Rat.zero_add _

theorem load_cons (x : Site) (a : Rat) (t : Trace) (p : Test) (es : List Edge) :
    load ((x,a)::t) p es =
      (if p x then (boundary x es : Rat) * a else 0) + load t p es := by
  unfold load boundary
  induction es with
  | nil => simp only [total,List.countP_nil]; split <;> grind
  | cons e es ih =>
    rw [total, total, ih, mass_cons, List.countP_cons]
    cases hp : p x <;> cases he : crosses e x <;> simp <;> grind

theorem load_nonneg (h : Nonneg t) (p : Test) (es : List Edge) : 0 ≤ load t p es := by
  induction t with
  | nil => rw [load_nil]; exact Rat.le_refl
  | cons x t ih =>
    obtain ⟨s,a⟩ := x
    obtain ⟨hn,ht⟩ := List.forall_mem_cons.mp h
    have := ih ht
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := boundary s es)) (show 0 ≤ a from hn)
    rw [load_cons]; split <;> grind

theorem mass_split (t : Trace) (p q : Test) :
    mass t (fun s => p s && q s) + mass t (fun s => !p s && q s) = mass t q := by
  induction t with
  | nil => simp only [mass,total]; grind
  | cons x t ih =>
    obtain ⟨s,a⟩ := x
    simp only [mass_cons]
    cases hp : p s <;> cases hq : q s <;> simp <;> grind

theorem load_cap (d : Dual i t) (p : Test) {es : List Edge} (sub : es ⊆ i.G.oriented) :
    load t p es + load t (fun x => !p x) es ≤ total Edge.weight es := by
  unfold load
  induction es with
  | nil => simp only [total]; grind
  | cons e es ih =>
    have := mass_split t p (crosses e)
    have := d.loads e (sub List.mem_cons_self)
    have := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
    simp only [total]
    grind

def mandatory (i : Input) : Test := fun s => i.fixed.any s.side

/-- A path connecting compulsory vertices. Cut connectivity suffices. -/
structure Arc where
  child : Nat
  parent : Nat
  route : List Edge

def Arc.Valid (i : Input) (a : Arc) : Prop :=
  a.child ∈ i.fixed ∧ a.parent ∈ i.fixed ∧
  (∀ f : Nat → Bool, f a.child ≠ f a.parent → ∃ e ∈ a.route, f e.u ≠ f e.v)

def Arc.inward (a : Arc) := separates a.child a.parent

structure Skeleton (i : Input) (es : List Edge) where
  arcs : List Arc
  extra : List Edge
  valid : ∀ a ∈ arcs, a.Valid i
  disjoint : es.Perm (arcs.flatMap Arc.route ++ extra)
  spans : ∀ f : Nat → Bool, f i.root = false → (∃ v ∈ i.fixed, f v = true) →
    ∃ a ∈ arcs, f a.child = true ∧ f a.parent = false

theorem Arc.charge {a : Arc} (h : a.Valid i) (indices : i.fixed ⊆ i.vertices) :
    2 * mass (run i).trace a.inward ≤ load (run i).trace (mandatory i) a.route := by
  obtain ⟨hc,hp,path⟩ := h
  let diff : Test := fun s => decide (s.side a.child ≠ s.side a.parent)
  have pair (u : Trace) : mass u diff =
      mass u a.inward + mass u (separates a.parent a.child) := by
    induction u with
    | nil => simp only [mass,total]; grind
    | cons x t ih =>
      obtain ⟨s,d⟩ := x
      simp only [mass_cons]
      unfold diff Arc.inward separates at *
      cases e₁ : s.side a.child <;> cases e₂ : s.side a.parent <;> simp <;> grind
  have same : mass (run i).trace a.inward = mass (run i).trace (separates a.parent a.child) :=
    symmetric_mass hc (indices hc) hp (indices hp)
  have both := pair (run i).trace
  have bound : mass (run i).trace diff ≤ load (run i).trace (mandatory i) a.route := by
    apply mass_cover (run_spec i).1.dual.positive a.route
      (fun e s => mandatory i s && crosses e s)
    intro x _ hx
    have ne : x.1.side a.child ≠ x.1.side a.parent := of_decide_eq_true hx
    obtain ⟨e,he,cut⟩ := path x.1.side ne
    refine ⟨e,he,Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true cut⟩⟩
    apply List.any_eq_true.mpr
    cases hh : x.1.side a.child with
    | true => exact ⟨_,hc,hh⟩
    | false => exact ⟨_,hp,by grind⟩
  grind

theorem Skeleton.charge {es : List Edge} (sk : Skeleton i es) (indices : i.fixed ⊆ i.vertices) :
    2 * mass (run i).trace (meets i i.fixed) ≤ load (run i).trace (mandatory i) es := by
  let tr := (run i).trace
  have positive : Nonneg tr := (run_spec i).1.dual.positive
  have cover : mass tr (meets i i.fixed) ≤ total (fun a => mass tr a.inward) sk.arcs := by
    apply mass_cover positive _ Arc.inward
    intro x _ hx
    obtain ⟨hn,hm⟩ := Bool.and_eq_true_iff.mp hx
    obtain ⟨a,ha,hc,hp⟩ := sk.spans x.1.side (by simpa [nonroot] using hn)
      (List.any_eq_true.mp hm)
    exact ⟨a,ha,by simp [Arc.inward,separates,hc,hp]⟩
  have sum (as : List Arc) (valid : ∀ a ∈ as, a.Valid i) :
      2 * total (fun a => mass tr a.inward) as ≤ load tr (mandatory i) (as.flatMap Arc.route) := by
    induction as with
    | nil => simp only [total,List.flatMap_nil,load]; grind
    | cons a as ih =>
      obtain ⟨ha,hr⟩ := List.forall_mem_cons.mp valid
      have hx : 2 * mass tr a.inward ≤ load tr (mandatory i) a.route := Arc.charge ha indices
      have := ih hr
      rw [total,List.flatMap_cons,load_append]
      grind
  have := sum sk.arcs sk.valid
  have := load_nonneg positive (mandatory i) sk.extra
  rw [load_perm sk.disjoint,load_append]
  change 2 * mass tr _ ≤ load tr _ _ + load tr _ _
  grind

end KMST.Growth
