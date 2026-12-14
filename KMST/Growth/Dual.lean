import KMST.Cut

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Finite growth traces. Each charge is one active component during
one interval. Its owner lies in the component and receives the interval
length as credit unless the component contains the root. -/
namespace KMST.Growth

structure Input where
  G : Graph
  root : Nat
  validRoot : root < G.n
  required : List Nat
  price : Rat
  priceNonneg : 0 ≤ price

def Input.fixed (i : Input) := i.root :: i.required
def Input.vertices (i : Input) := List.range i.G.n

structure Site where
  side : Nat → Bool
  owner : Nat
  own : side owner = true

abbrev Trace := List (Site × Rat)
abbrev Test := Site → Bool

def term (p : Test) (x : Site × Rat) : Rat := if p x.1 then x.2 else 0
def mass (t : Trace) (p : Test) := total (term p) t
def rate (ss : List Site) (p : Test) := total (fun s => if p s then 1 else 0) ss
def extend (t : Trace) (ss : List Site) (dt : Rat) := ss.map (fun s => (s,dt)) ++ t

def Nonneg (t : Trace) := ∀ x ∈ t, 0 ≤ x.2

variable {t : Trace} {i : Input} {p q : Test}

theorem mass_cons (s : Site) (a : Rat) (u : Trace) (P : Test) :
    mass ((s,a)::u) P = (if P s then a else 0) + mass u P := rfl

theorem rate_nonneg (ss : List Site) (p : Test) : 0 ≤ rate ss p := by
  unfold rate
  induction ss with
  | nil => exact Rat.le_refl
  | cons s ss ih => rw [total]; split <;> grind

theorem rate_pos {ss : List Site} {s : Site} (h : s ∈ ss) (hit : p s = true) :
    0 < rate ss p := by
  induction ss with
  | nil => contradiction
  | cons a ss ih =>
    have hn := rate_nonneg ss p
    change 0 < (if p a then (1 : Rat) else 0) + rate ss p
    rcases List.mem_cons.mp h with rfl | h
    · rw [if_pos hit]; grind
    · have := ih h
      split <;> grind

theorem rate_zero {ss : List Site} (skip : ∀ s ∈ ss, p s = false) : rate ss p = 0 := by
  unfold rate
  induction ss with
  | nil => rfl
  | cons a ss ih =>
    obtain ⟨hn, ht⟩ := List.forall_mem_cons.mp skip
    simp only [total, hn, Bool.false_eq_true, if_false, ih ht, Rat.zero_add]

theorem mass_extend (u : Trace) (ss : List Site) (dt : Rat) (P : Test) :
    mass (extend u ss dt) P = mass u P + dt * rate ss P := by
  induction ss with
  | nil => simp only [extend, List.map_nil, List.nil_append, rate, total]; grind
  | cons a ss ih =>
    change mass ((a,dt)::extend u ss dt) P =
      mass u P + dt * ((if P a then 1 else 0) + rate ss P)
    rw [mass_cons, ih]
    split <;> grind

theorem mass_nonneg (h : Nonneg t) (P : Test) : 0 ≤ mass t P := by
  induction t with
  | nil => exact Rat.le_refl
  | cons x t ih =>
    obtain ⟨s,a⟩ := x
    obtain ⟨hn, ht⟩ := List.forall_mem_cons.mp h
    have := ih ht
    change 0 ≤ a at hn
    rw [mass_cons]; split <;> grind

theorem mass_mono (h : Nonneg t)
    (imp : ∀ x ∈ t, p x.1 = true → q x.1 = true) : mass t p ≤ mass t q := by
  induction t with
  | nil => exact Rat.le_refl
  | cons x t ih =>
    obtain ⟨s,a⟩ := x
    obtain ⟨hn, ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨hx, hi⟩ := List.forall_mem_cons.mp imp
    have := ih ht hi
    change 0 ≤ a at hn
    change p s = true → q s = true at hx
    rw [mass_cons, mass_cons]
    split <;> split <;> grind

theorem mass_union (h : Nonneg t) (p q : Test) :
    mass t (fun s => p s || q s) ≤ mass t p + mass t q := by
  induction t with
  | nil => simp only [mass, total]; grind
  | cons x t ih =>
    obtain ⟨s,a⟩ := x
    obtain ⟨hn, ht⟩ := List.forall_mem_cons.mp h
    have := ih ht
    change 0 ≤ a at hn
    rw [mass_cons, mass_cons, mass_cons]
    cases hp : p s <;> cases hq : q s <;> simp <;> grind

theorem mass_cover {α : Type} (h : Nonneg t) (xs : List α) (tests : α → Test)
    (cover : ∀ x ∈ t, p x.1 = true → ∃ a ∈ xs, tests a x.1 = true) :
    mass t p ≤ total (fun a => mass t (tests a)) xs := by
  have sub : mass t p ≤ mass t (fun s => xs.any (fun a => tests a s)) :=
    mass_mono h (fun x hx hp => List.any_eq_true.mpr (cover x hx hp))
  refine Rat.le_trans sub ?_
  clear sub cover
  induction xs with
  | nil =>
    have zero : mass t (fun _ => false) = 0 := by
      clear h
      induction t with
      | nil => rfl
      | cons x t ih => rw [mass_cons, ih]; simp [Rat.zero_add]
    simp only [List.any_nil, total, zero]; exact Rat.le_refl
  | cons a xs ih =>
    rw [total]
    simp only [List.any_cons]
    have hu := mass_union h (tests a) (fun s => xs.any fun b => tests b s)
    grind

def crosses (e : Edge) : Test := fun s => decide (s.side e.u ≠ s.side e.v)
def nonroot (i : Input) : Test := fun s => !s.side i.root
def owner (i : Input) (v : Nat) : Test := fun s => nonroot i s && (s.owner == v)
def assigned (i : Input) (vs : List Nat) : Test :=
  fun s => nonroot i s && decide (s.owner ∈ vs)
def meets (i : Input) (vs : List Nat) : Test := fun s => nonroot i s && vs.any s.side
def lower (i : Input) (t : Trace) (k : Nat) : Rat :=
  mass t (nonroot i) - i.price * ((i.G.n-k : Nat) : Rat)

/-- The ordinary run uses a common price. During prediction each vertex
instead receives its own balance, fixed for the duration of that run. -/
class Funding where
  amount : Input → Nat → Rat
  nonneg : ∀ i v, 0 ≤ amount i v

@[reducible] instance uniformFunding : Funding :=
  ⟨fun i _ => i.price,fun i _ => i.priceNonneg⟩

abbrev allowance [p : Funding] (i : Input) (v : Nat) := p.amount i v

@[simp] theorem allowance_uniform (i : Input) (v : Nat) :
    allowance i v = i.price := rfl

section
variable [funding : Funding]

structure Dual (i : Input) (t : Trace) : Prop where
  positive : Nonneg t
  index : ∀ x ∈ t, x.1.owner ∈ i.vertices
  loads : ∀ e ∈ i.G.oriented, mass t (crosses e) ≤ e.weight
  funds : ∀ v ∈ i.vertices, v ∉ i.fixed → mass t (owner i v) ≤ allowance i v

theorem Dual.assigned_le (d : Dual i t) (vs : List Nat) :
    mass t (assigned i vs) ≤ mass t (meets i vs) := by
  apply mass_mono d.positive
  intro x _ hx
  obtain ⟨nr,mem⟩ := Bool.and_eq_true_iff.mp hx
  exact Bool.and_eq_true_iff.mpr ⟨nr, List.any_eq_true.mpr ⟨_, of_decide_eq_true mem, x.1.own⟩⟩

theorem Dual.meets_le (d : Dual i t) {vs : List Nat} {es : List Edge}
    (tree : Builds i.G vs es) (root : i.root ∈ vs) :
    mass t (meets i vs) ≤ total Edge.weight es := by
  have h : mass t (meets i vs) ≤ total (fun e => mass t (crosses e)) es := by
    apply mass_cover d.positive es crosses
    intro x _ hx
    obtain ⟨nr,hm⟩ := Bool.and_eq_true_iff.mp hx
    obtain ⟨v,hv,hside⟩ := List.any_eq_true.mp hm
    have zero : x.1.side i.root = false := by simpa [nonroot] using nr
    obtain ⟨e,he,hne⟩ := tree.crossing (S := x.1.side) hv root (by simp [zero,hside])
    exact ⟨e, he, decide_eq_true hne⟩
  refine Rat.le_trans h ?_
  have sub := tree.in_graph
  clear h tree
  induction es with
  | nil => exact Rat.le_refl
  | cons e es ih =>
    have := d.loads e (sub List.mem_cons_self)
    have := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
    rw [total, total]
    grind

end

theorem Dual.outside (d : Dual i t) (vs : List Nat) (fixed : i.fixed ⊆ vs)
    (bounded : ∀ v ∈ vs, v < i.G.n) (nd : vs.Nodup) :
    mass t (nonroot i) ≤ mass t (assigned i vs) +
      i.price * ((i.G.n - vs.length : Nat) : Rat) := by
  let rest := i.vertices.filter (fun v => decide (v ∉ vs))
  have away : ∀ v ∈ rest, v ∈ i.vertices ∧ v ∉ vs := by
    intro v hv
    exact ⟨(List.mem_filter.mp hv).1, of_decide_eq_true (List.mem_filter.mp hv).2⟩
  have len : rest.length ≤ i.G.n - vs.length := by
    have nd' : rest.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
    have both : (vs ++ rest).Nodup := List.nodup_append.mpr ⟨nd,nd',by
      intro a ha b hb eq
      exact (away b hb).2 (eq ▸ ha)⟩
    have sub : vs ++ rest ⊆ i.vertices := by
      intro a ha
      rcases List.mem_append.mp ha with hv | hv
      · exact List.mem_range.mpr (bounded a hv)
      · exact (away a hv).1
    have hh := length_subset both sub
    rw [List.length_append, Input.vertices, List.length_range] at hh
    omega
  have funds' (us : List Nat) (sub : us ⊆ rest) :
      total (fun v => mass t (owner i v)) us ≤ i.price * (us.length : Rat) := by
    induction us with
    | nil => simp only [total, List.length_nil]; grind
    | cons x xs ih =>
      obtain ⟨h₁,h₂⟩ := away x (sub List.mem_cons_self)
      have : mass t (owner i x) ≤ i.price := d.funds x h₁ (fun h => h₂ (fixed h))
      have := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
      rw [total, List.length_cons, Rat.natCast_add]
      grind
  let test : Option Nat → Test := fun a => match a with
    | none => assigned i vs
    | some v => owner i v
  have cover : mass t (nonroot i) ≤ total (fun a => mass t (test a)) (none :: rest.map some) := by
    apply mass_cover d.positive _ test
    intro x hx hr
    by_cases hv : x.1.owner ∈ vs
    · exact ⟨none, List.mem_cons_self, Bool.and_eq_true_iff.mpr ⟨hr,decide_eq_true hv⟩⟩
    · have hm : x.1.owner ∈ rest := List.mem_filter.mpr ⟨d.index x hx, decide_eq_true hv⟩
      exact ⟨some x.1.owner, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hm,rfl⟩),
        Bool.and_eq_true_iff.mpr ⟨hr,by simp⟩⟩
  have mapped (us : List Nat) : total (fun a => mass t (test a)) (us.map some) =
      total (fun v => mass t (owner i v)) us := by
    induction us with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,total,total,ih]
  rw [total, mapped] at cover
  have h := funds' rest (List.Subset.refl _)
  have h' := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr len) i.priceNonneg
  change mass t (nonroot i) ≤ mass t (assigned i vs) + _ at cover
  grind

theorem Dual.lower_bound (d : Dual i t) {k : Nat} {s : Tree}
    (ok : Feasible i.G k s) (fix : i.fixed ⊆ s.vertices) :
    lower i t k ≤ mass t (assigned i s.vertices) ∧
    mass t (assigned i s.vertices) ≤ mass t (meets i s.vertices) ∧
    mass t (meets i s.vertices) ≤ s.cost := by
  have h := d.outside s.vertices fix ok.tree.valid ok.tree.distinct
  rw [ok.quota] at h
  exact ⟨by unfold lower; grind, d.assigned_le _,
    d.meets_le ok.tree (fix (by simp [Input.fixed]))⟩

end KMST.Growth
