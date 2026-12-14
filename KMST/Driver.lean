import KMST.Guesses
import KMST.Seed
import KMST.Check
import KMST.Metric.Retain

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The outer enumeration and reduction to per-guess obligations. The
driver is a mathematical list specification, with no space claim. There
is one slot for a prize invocation per guess. The per-guess cost must
cover generating the guess, processing it and comparing its candidate. -/
namespace KMST.Driver

def limit : Nat := 2 + 4 * (resolution+1) * resolution

theorem limit_eq :
    (limit : Rat) = 2 + 4 * (1 + explicit.eta) / (explicit.eta * explicit.eta) := by
  have h := Rat.mul_pos parameters_valid.etaLo parameters_valid.etaLo
  suffices e : (limit:Rat) * (explicit.eta*explicit.eta) =
      (2+4*(1+explicit.eta)/(explicit.eta*explicit.eta)) * (explicit.eta*explicit.eta) from
    Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [e];exact Rat.le_refl) h)
      (Rat.le_of_mul_le_mul_right (by rw [e];exact Rat.le_refl) h)
  rw [Rat.add_mul,Rat.div_mul_cancel (by grind)]
  simp only [limit,Rat.natCast_add,Rat.natCast_mul]
  have := resolution_eta
  change (2 + 4 * ((resolution:Rat)+1) * resolution) * _ = _
  rw [show (2 + 4 * ((resolution:Rat)+1) * resolution) * (explicit.eta*explicit.eta) =
    2*(explicit.eta*explicit.eta) + 4*((resolution:Rat)*explicit.eta + explicit.eta)*
    ((resolution:Rat)*explicit.eta) by grind,resolution_eta,Rat.mul_one]

/-- Padding by a skip or a vertex in each position. Duplicates and
malformed compulsory sets may be discarded by the per-guess procedure. -/
def tuples (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 =>
    let prev := tuples n d
    prev ++ (List.range n).flatMap (fun v => prev.map (v :: ·))

private theorem length_flat {α β : Type} (xs : List α) (f : α → List β)
    (m : Nat) (h : ∀ x, (f x).length = m) :
    (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

theorem tuples_count (n d : Nat) : (tuples n d).length = (n+1)^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [tuples, List.length_append, length_flat _ _ ((tuples n d).length) (by simp),
      List.length_range, ih, Nat.pow_succ, Nat.mul_comm _ (n+1), Nat.succ_mul, Nat.add_comm]

theorem tuples_cover {n d : Nat} (A : List Nat)
    (small : A.length ≤ d) (valid : ∀ v ∈ A, v < n) : A ∈ tuples n d := by
  induction d generalizing A with
  | zero =>
    have : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [tuples, this]
  | succ d ih =>
    rw [tuples]
    cases A with
    | nil => exact List.mem_append_left _ (ih _ (by simp) valid)
    | cons v vs =>
      obtain ⟨hv, hvs⟩ := List.forall_mem_cons.mp valid
      rw [List.length_cons] at small
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨v, List.mem_range.mpr hv, List.mem_map.mpr ⟨vs, ih vs (by omega) hvs, rfl⟩⟩)

abbrev Key := Rat × List Nat

def keys (n N d : Nat) : List Key :=
  (Grid.grid explicit resolution N).flatMap fun B => (tuples n d).map (Prod.mk B)

theorem count (n N d : Nat) :
    (keys n N d).length = ((3*resolution) * N + 1) * (n+1)^d := by
  unfold keys
  rw [length_flat _ _ ((tuples n d).length) (by simp), Grid.count, tuples_count]
  rw [show 3*(resolution*N) = (3*resolution)*N by rw [Nat.mul_assoc]]

theorem included {n N d : Nat} {B : Rat} {A : List Nat}
    (hb : B ∈ Grid.grid explicit resolution N) (small : A.length ≤ d)
    (valid : ∀ v ∈ A, v < n) : (B, A) ∈ keys n N d :=
  List.mem_flatMap.mpr ⟨B, hb, List.mem_map.mpr ⟨A, tuples_cover A small valid, rfl⟩⟩

structure Attempt where
  answer : Option Tree
  prize : Bool
  steps : Nat

structure Plan where
  setup : Nat
  eval : Key → Attempt

def charges (f : Key → Nat) : List Key → Nat
  | [] => 0
  | a :: xs => f a + charges f xs

theorem charges_bound {f : Key → Nat} {xs : List Key} {c : Nat}
    (h : ∀ a ∈ xs, f a ≤ c) : charges f xs ≤ xs.length * c := by
  induction xs with
  | nil => simp [charges]
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.forall_mem_cons.mp h
    rw [charges, List.length_cons, Nat.succ_mul, Nat.add_comm _ c]
    exact Nat.add_le_add ha (ih ht)

def regionOf (G : Graph) (a : Key) := Metric.retained G (rho explicit a.1) a.2

/-- An attempt returns a tree in the locally numbered retained metric.
Expansion, trimming and validation are done uniformly by the driver. -/
def Plan.reconstruct (P : Plan) (G : Graph) (k : Nat) (a : Key) :=
  (P.eval a).answer.map (Metric.restore G (regionOf G a) k)

def Plan.candidates (P : Plan) (G : Graph) (k : Nat) (xs : List Key) :=
  xs.filterMap (P.reconstruct G k)
def Plan.answer (P : Plan) (G : Graph) (k : Nat) (xs : List Key) :=
  (choose (Seed.initial G k) ((P.candidates G k xs).filter (checkTree G k))).1
def Plan.work (P : Plan) (xs : List Key) := P.setup + charges (fun a => (P.eval a).steps) xs
def Plan.calls (P : Plan) (xs : List Key) := charges (fun a => if (P.eval a).prize then 1 else 0) xs

theorem Plan.call_bound (P : Plan) (n N d : Nat) :
    P.calls (keys n N d) ≤ ((3*resolution) * N + 1) * (n+1)^d := by
  rw [← count, ← Nat.mul_one (keys n N d).length]
  apply charges_bound
  intro a _
  split <;> decide

def envelope (K e N : Nat) := K * (N+1)^e

theorem Plan.time_bound (P : Plan) {n N d K e : Nat} (hn : n ≤ N)
    (hs : P.setup ≤ envelope K e N)
    (ht : ∀ a ∈ keys n N d, (P.eval a).steps ≤ envelope K e N) :
    P.work (keys n N d) ≤ envelope ((3*resolution+2)*K) (d+1+e) N := by
  have hc := charges_bound (f := fun a => (P.eval a).steps) ht
  rw [count] at hc
  have h₁ : (3*resolution) * N + 1 ≤ (3*resolution+1) * (N+1) := by rw [Nat.add_mul,Nat.mul_add,Nat.one_mul];omega
  have h₂ := Nat.pow_le_pow_left (Nat.succ_le_succ hn) d
  have h₃ := Nat.mul_le_mul h₁ h₂
  have h₄ : 1 + ((3*resolution)*N+1)*(n+1)^d ≤ (3*resolution+2)*(N+1)^(d+1) := by
    rw [Nat.mul_assoc (3*resolution+1), Nat.mul_comm (N+1), ← Nat.pow_succ] at h₃
    change ((3*resolution)*N+1)*(n+1)^d ≤ (3*resolution+1)*(N+1)^(d+1) at h₃
    have := Nat.one_le_pow (d+1) (N+1) (by omega)
    rw [show 3*resolution+2 = (3*resolution+1)+1 by omega, Nat.add_mul (3*resolution+1) 1, Nat.one_mul]
    omega
  have h₅ := Nat.mul_le_mul_right (envelope K e N) h₄
  rw [Nat.add_mul, Nat.one_mul] at h₅
  refine Nat.le_trans (Nat.add_le_add hs hc) (Nat.le_trans h₅ ?_)
  unfold envelope
  rw [Nat.pow_add (N+1) (d+1) e, Nat.mul_assoc (3*resolution+2), Nat.mul_assoc (3*resolution+2),
    ← Nat.mul_assoc ((N+1)^(d+1)), Nat.mul_comm _ K, Nat.mul_assoc K]
  exact Nat.le_refl _

open Growth

def GoodGuess (G : Graph) (D : Distances G) (t : Tree) (B : Rat) (r : Nat) (A : List Nat) :=
  (r::A).Nodup ∧ (r::A) ⊆ t.vertices ∧
  (∀ v ∈ t.vertices, Near D (rho explicit B) (r :: A) v) ∧
  (∀ i : Input, i.root = r → i.required = A → Nonempty (Skeleton i t.edges))

theorem anchor_count {n : Nat} {B C : Rat} (pos : 0 < C) (g : Guess explicit B C)
    (cover : ((n : Rat) - 2) * rho explicit B ≤ 4*C) : n ≤ limit := by
  have he := parameters_valid.etaLo
  have hb : 0 < B := by
    have := g.nonneg
    have := g.above
    by_cases h : B = 0
    · rw [h,Rat.mul_zero] at this
      grind
    · grind
  have hr : 0 < rho explicit B := Rat.mul_pos he (Rat.mul_pos he hb)
  have eq : ((limit : Rat)-2) * explicit.eta * explicit.eta = 4*(1+explicit.eta) :=
    by
      have pos := Rat.mul_pos he he
      rw [limit_eq,show ∀ x : Rat, 2+x-2 = x by intro;grind,Rat.mul_assoc,
        Rat.div_mul_cancel (by grind)]
  have hc := congrArg (· * B) eq
  have hu := g.above
  apply Rat.natCast_le_natCast.mp
  apply Rat.le_of_mul_le_mul_right _ hr
  unfold rho h at *
  grind

theorem good_guess {G : Graph} {k : Nat} {t : Tree} {B : Rat}
    (D : Distances G) (f : Feasible G k t) (pos : 0 < t.cost) (g : Guess explicit B t.cost) :
    ∃ r A, GoodGuess G D t B r A ∧ (r :: A).length ≤ limit ∧ (r :: A).length ≤ k := by
  obtain ⟨r,A,nd,sub,cover,bound,sk⟩ := anchors f.tree D (g.errors parameters_valid).1
  exact ⟨r,A,⟨nd,sub,cover,sk⟩,anchor_count pos g bound,
    Nat.le_trans (length_subset nd sub) (Nat.le_of_eq f.quota)⟩

/-- Only guesses meeting the proved geometric conditions need a
successful reconstruction. No optimum is passed to the algorithm. -/
structure Correct (P : Plan) (G : Graph) (k d : Nat) : Prop where
  budget : limit ≤ d
  perGuess : Connected G → ∀ (B : Rat) (r : Nat) (A : List Nat),
    (r :: A).length ≤ limit → (r :: A).length ≤ k →
    let R := regionOf G (B,r::A)
    let H := Metric.closure G R
    ∀ t, Metric.Ready H k t (rho explicit B) (Metric.code R r) (A.map (Metric.code R)) →
    0 < t.cost → Guess explicit B t.cost →
    ∃ u m, (P.eval (B,r::A)).answer = some u ∧ k ≤ m ∧ Feasible H m u ∧ Witness t.cost u.cost

theorem restore_witness {C : Rat} {x y : Tree}
    (le : x.cost ≤ y.cost) (w : Witness C y.cost) : Witness C x.cost := by
  cases w with
  | zero free => exact .zero (Rat.le_antisymm (by rw [free] at le; exact le) x.nonneg)
  | fromRun g e h cost => exact .fromRun g e h (Rat.le_trans le cost)

theorem Correct.original {P : Plan} {G : Graph} {k d : Nat} (correct : Correct P G k d)
    {t : Tree} {B : Rat} {r : Nat} {A : List Nat}
    (conn : Connected G) (pos : 0 < k) (opt : Optimal G k t)
    (hp : 0 < t.cost) (g : Guess explicit B t.cost)
    (gg : GoodGuess G (Metric.distances G conn) t B r A)
    (small : (r :: A).length ≤ limit) (room : (r :: A).length ≤ k) :
    ∃ u, P.reconstruct G k (B,r::A) = some u ∧ Feasible G k u ∧ Witness t.cost u.cost := by
  obtain ⟨ready,cost⟩ := Metric.prepare conn opt gg.1 gg.2.1 gg.2.2.1 gg.2.2.2
  obtain ⟨u,m,eq,le,ft,cert⟩ := correct.perGuess conn B r A small room _ ready
    (by rw [cost];exact hp) (by rw [cost];exact g)
  obtain ⟨fu,bound⟩ := Metric.restore_spec conn (Metric.region G _ _) ft pos le
  rw [cost] at cert
  exact ⟨_,by rw [Plan.reconstruct,eq];rfl,fu,restore_witness bound cert⟩

theorem Plan.valid {G : Graph} {k : Nat} (P : Plan) (xs : List Key)
    (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    ∀ s ∈ Seed.initial G k :: (P.candidates G k xs).filter (checkTree G k), Feasible G k s := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact Seed.feasible conn pos cap
  · exact checkTree_iff.mp (List.mem_filter.mp hs).2

theorem Plan.fallback {G : Graph} {k : Nat} (P : Plan) (xs : List Key)
    (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    Feasible G k (P.answer G k xs) ∧
    ∀ t, Feasible G k t → (P.answer G k xs).cost ≤ ((k-1 : Nat) : Rat) * t.cost := by
  obtain ⟨mem, best, _⟩ := choose_spec (Seed.initial G k)
    ((P.candidates G k xs).filter (checkTree G k))
  exact ⟨P.valid xs conn pos cap _ mem, fun t ht =>
    Rat.le_trans (best _ List.mem_cons_self) (Seed.bound pos ht)⟩

theorem Plan.approx {P : Plan} {G : Graph} {k d : Nat}
    (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) (correct : Correct P G k d) :
    Approx G k (P.answer G k (keys G.n (bits (G.encode k)) d)) := by
  apply selected_194281 conn pos cap
  constructor
  · exact P.valid _ conn pos cap
  · intro t opt
    by_cases h : t.cost = 0
    · exact ⟨Seed.initial G k, by simp, .zero (Seed.zero pos opt.1 h)⟩
    have hp : 0 < t.cost := by have := t.nonneg; grind
    obtain ⟨B, hb, g⟩ := Grid.actual opt.1 cap hp
    obtain ⟨r,A,gg,small,room⟩ := good_guess (Metric.distances G conn) opt.1 hp g
    obtain ⟨u,eq,fu,cert⟩ := correct.original conn pos opt hp g gg small room
    have valid : ∀ v ∈ r::A, v < G.n := fun v hv => opt.1.tree.valid v (gg.2.1 hv)
    exact ⟨u, List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨List.mem_filterMap.mpr ⟨(B,r::A), included hb (Nat.le_trans small correct.budget) valid, eq⟩,
        checkTree_iff.mpr fu⟩), cert⟩

end KMST.Driver
