import KMST.Growth.Load

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Early and late charges for the same set X in the transport proof.
No price monotonicity of individual assignments is assumed. -/
namespace KMST.Growth

def terminals (i : Input) (O X : List Nat) (v : Nat) :=
  v ∈ i.fixed ∨ (v ∈ O ∧ v ∈ X)

def extra (i : Input) (O X : List Nat) :=
  i.vertices.filter fun v => decide (v ∈ X ∧ v ∉ O)

def discount (i : Input) (X : List Nat) : Test := fun s =>
  !mandatory i s && X.any s.side

def survives (i : Input) (O X : List Nat) : Test := fun s =>
  meets i O s && !discount i X s

def reprice (i : Input) (mu : Rat) (hm : 0 ≤ mu) : Input :=
  {i with price := mu, priceNonneg := hm}

variable {i : Input} {t : Trace} {O X : List Nat} {P : List Edge}

theorem mass_subadd (h : Nonneg t) {p q r : Test}
    (inc : ∀ x ∈ t, p x.1 = true → q x.1 = true ∨ r x.1 = true) :
    mass t p ≤ mass t q + mass t r :=
  Rat.le_trans (mass_mono h (q := fun s => q s || r s)
    (fun x hx hp => Bool.or_eq_true_iff.mpr (inc x hx hp))) (mass_union h q r)

theorem assigned_funds (d : Dual i t) {us : List Nat}
    (out : ∀ v ∈ us, v ∈ i.vertices ∧ v ∉ i.fixed) :
    mass t (assigned i us) ≤ i.price * (us.length : Rat) := by
  have cover : mass t (assigned i us) ≤ total (fun v => mass t (owner i v)) us := by
    apply mass_cover d.positive _ (owner i)
    intro x _ hx
    obtain ⟨nr,hv⟩ := Bool.and_eq_true_iff.mp hx
    exact ⟨x.1.owner,of_decide_eq_true hv,Bool.and_eq_true_iff.mpr ⟨nr,by simp⟩⟩
  refine Rat.le_trans cover ?_
  clear cover
  induction us with
  | nil => simp only [total,List.length_nil]; grind
  | cons v vs ih =>
    obtain ⟨⟨hv,away⟩,rest⟩ := List.forall_mem_cons.mp out
    have : mass t (owner i v) ≤ i.price := d.funds v hv away
    have := ih rest
    rw [total,List.length_cons,Rat.natCast_add]
    grind

theorem extra_spec (i : Input) (O X : List Nat) (v : Nat) :
    v ∈ extra i O X ↔ v ∈ i.vertices ∧ v ∈ X ∧ v ∉ O := by simp [extra]

theorem early_bound (d : Dual i t) (fixed : i.fixed ⊆ O)
    (paths : Connects i.root (terminals i O X) P) (input : P ⊆ i.G.oriented) :
    mass t (assigned i X) ≤ total Edge.weight P + i.price * ((extra i O X).length : Rat) := by
  let common := O.filter fun v => decide (v ∈ X)
  have decomp : mass t (assigned i X) ≤ mass t (assigned i common) +
      mass t (assigned i (extra i O X)) := by
    apply mass_subadd d.positive
    intro x hx h
    obtain ⟨nr,own⟩ := Bool.and_eq_true_iff.mp h
    have mem : x.1.owner ∈ X := of_decide_eq_true own
    by_cases ho : x.1.owner ∈ O
    · exact Or.inl (Bool.and_eq_true_iff.mpr ⟨nr,decide_eq_true
        (show x.1.owner ∈ common from List.mem_filter.mpr ⟨ho,own⟩)⟩)
    · have he := (extra_spec i O X _).mpr ⟨d.index _ hx, mem,ho⟩
      exact Or.inr (Bool.and_eq_true_iff.mpr ⟨nr,decide_eq_true he⟩)
  have paid := assigned_funds d (us := extra i O X) (by
    intro v hv
    obtain ⟨hi,_,ho⟩ := (extra_spec i O X v).mp hv
    exact ⟨hi,fun h => ho (fixed h)⟩)
  have cover : mass t (assigned i common) ≤ total (fun e => mass t (crosses e)) P := by
    apply mass_cover d.positive P crosses
    intro x _ hx
    obtain ⟨nr,own⟩ := Bool.and_eq_true_iff.mp hx
    have mem : x.1.owner ∈ common := of_decide_eq_true own
    obtain ⟨ho,hx⟩ := List.mem_filter.mp mem
    have term : terminals i O X x.1.owner := Or.inr ⟨ho,of_decide_eq_true hx⟩
    have hr : x.1.side i.root = false := by simpa [nonroot] using nr
    have cross := paths.cross (s := x.1) term (by rw [x.1.own,hr]; decide)
    obtain ⟨e,he,cut⟩ := boundary_pos.mp cross
    exact ⟨e,he,decide_eq_true cut⟩
  have capacity (es : List Edge) (sub : es ⊆ i.G.oriented) :
      total (fun e => mass t (crosses e)) es ≤ total Edge.weight es := by
    induction es with
    | nil => exact Rat.le_refl
    | cons e es ih =>
      have := d.loads e (sub List.mem_cons_self)
      have := ih (fun _ he => sub (List.mem_cons_of_mem _ he))
      rw [total,total]
      grind
  have := capacity P input
  grind

theorem late_bound (d : Dual i t) (X : List Nat) (fixed : i.fixed ⊆ O)
    (valid : ∀ v ∈ O, v < i.G.n) (nd : O.Nodup) :
    lower i t O.length - mass t (discount i X) + i.price * ((extra i O X).length : Rat) ≤
      mass t (survives i O X) := by
  let rest := extra i O X
  have hs : ∀ v ∈ rest, v ∈ i.vertices ∧ v ∈ X ∧ v ∉ O :=
    fun v hv => (extra_spec _ _ _ v).mp hv
  have nd' : rest.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  have noDup : (O ++ rest).Nodup := List.nodup_append.mpr ⟨nd,nd',by
    intro a ha b hb eq
    exact (hs b hb).2.2 (eq ▸ ha)⟩
  have incl : O ++ rest ⊆ i.vertices := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact List.mem_range.mpr (valid _ hv)
    · exact (hs _ hv).1
  have len := length_subset noDup incl
  rw [Input.vertices,List.length_range,List.length_append] at len
  have eq : ((i.G.n-O.length : Nat) : Rat) =
      ((i.G.n-(O ++ rest).length : Nat) : Rat) + (rest.length : Rat) := by
    rw [← Rat.natCast_add,List.length_append]
    congr 1
    omega
  have hout := d.outside (O ++ rest) (fun _ hv => List.mem_append_left _ (fixed hv))
    (fun _ hv => List.mem_range.mp (incl hv)) noDup
  have inner : mass t (assigned i (O ++ rest)) ≤
      mass t (survives i O X) + mass t (discount i X) := by
    apply mass_subadd d.positive
    intro x _ h
    obtain ⟨nr,ho⟩ := Bool.and_eq_true_iff.mp h
    cases hit : discount i X x.1 with
    | true => exact Or.inr rfl
    | false =>
      left
      apply Bool.and_eq_true_iff.mpr
      refine ⟨Bool.and_eq_true_iff.mpr ⟨nr,?_⟩,by simp [hit]⟩
      apply List.any_eq_true.mpr
      have mem : x.1.owner ∈ O ++ rest := of_decide_eq_true ho
      rcases List.mem_append.mp mem with mem | mem
      · exact ⟨_,mem,x.1.own⟩
      · have meetX : X.any x.1.side = true :=
          List.any_eq_true.mpr ⟨_,(hs _ mem).2.1,x.1.own⟩
        have mand : mandatory i x.1 = true := by
          unfold discount at hit
          simp [meetX] at hit
          exact hit
        obtain ⟨y,hy,side⟩ := List.any_eq_true.mp mand
        exact ⟨y,fixed hy,side⟩
  unfold lower
  rw [eq]
  change _ - _ + i.price * (rest.length : Rat) ≤ _
  grind

end KMST.Growth
