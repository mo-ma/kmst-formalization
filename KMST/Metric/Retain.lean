import KMST.Metric.Expansion

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Filtering by the guessed compulsory neighborhood, translating its
comparison tree, and transporting its disjoint path decomposition. -/
namespace KMST.Metric
open Growth

def retained (G : Graph) (tol : Rat) (A : List Nat) :=
  (List.range G.n).filter fun v => A.any fun a => decide (distance G v a ≤ tol)

def designated (G : Graph) (tol : Rat) (A : List Nat) (v : Nat) :=
  (A.find? (fun a => decide (distance G v a ≤ tol))).getD 0

variable {G : Graph} {R A : List Nat} {v r k : Nat} {tol : Rat} {t : Tree}

theorem region (G : Graph) (tol : Rat) (A : List Nat) : Region G (retained G tol A) :=
  ⟨List.Nodup.sublist List.filter_sublist List.nodup_range,
    fun _ h => List.mem_range.mp (List.mem_filter.mp h).1⟩

theorem retained_iff : v ∈ retained G tol A ↔ v < G.n ∧ ∃ a ∈ A, distance G v a ≤ tol := by
  simp [retained,List.any_eq_true]

theorem designated_spec (hv : v ∈ retained G tol A) :
    designated G tol A v ∈ A ∧ distance G v (designated G tol A v) ≤ tol := by
  unfold designated
  cases eq : A.find? (fun a => decide (distance G v a ≤ tol)) with
  | none =>
    obtain ⟨_,a,ha,le⟩ := retained_iff.mp hv
    exact False.elim (List.find?_eq_none.mp eq a ha (decide_eq_true le))
  | some a =>
    have found := List.find?_some eq
    exact ⟨List.mem_of_find?_eq_some eq,of_decide_eq_true found⟩

theorem retained_cover (conn : Connected G) (b : Builds G t.vertices t.edges)
    (sub : A ⊆ t.vertices) (cover : ∀ v ∈ t.vertices, Near (distances G conn) tol A v) :
    t.vertices ⊆ retained G tol A := by
  intro v hv
  obtain ⟨a,ha,near⟩ := cover _ hv
  refine retained_iff.mpr ⟨b.valid _ hv,a,ha,?_⟩
  simpa only [distances,if_pos (And.intro (b.valid _ hv) (b.valid _ (sub ha)))] using near

def liftArc (G : Graph) (R : List Nat) (a : Arc) : Arc :=
  ⟨code R a.child,code R a.parent,a.route.map (liftEdge G R)⟩

def liftSkeleton {i j : Input} {es : List Edge} (G : Graph) (R : List Nat)
    (s : Skeleton i es) (root : j.root = code R i.root)
    (fixed : j.fixed = i.fixed.map (code R)) :
    Skeleton j (es.map (liftEdge G R)) where
  arcs := s.arcs.map (liftArc G R)
  extra := s.extra.map (liftEdge G R)
  valid := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hc,hp,route⟩ := s.valid _ hx
    unfold Arc.Valid
    rw [fixed]
    refine ⟨List.mem_map_of_mem hc,List.mem_map_of_mem hp,?_⟩
    intro f diff
    obtain ⟨e,he,ne⟩ := route (fun v => f (code R v)) diff
    exact ⟨liftEdge G R e,List.mem_map_of_mem he,ne⟩
  disjoint := by
    simpa only [List.map_append,List.map_flatMap,List.flatMap_map,liftArc]
      using s.disjoint.map (liftEdge G R)
  spans := by
    intro f fr hit
    rw [root] at fr
    rw [fixed] at hit
    obtain ⟨v,hv,yes⟩ := hit
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,left,right⟩ := s.spans (fun u => f (code R u)) fr ⟨x,hx,yes⟩
    exact ⟨liftArc G R a,List.mem_map_of_mem ha,left,right⟩

def shortLink (G : Graph) (tol : Rat) (A : List Nat) (x : Nat) :=
  let R := retained G tol A
  link G R x (code R (designated G tol A (decode R x)))

theorem shortLink_spec (sub : A ⊆ retained G tol A)
    (hx : v < (retained G tol A).length) :
    let R := retained G tol A
    let e := shortLink G tol A v
    e ∈ (closure G R).edges ∧ e.u = v ∧ e.v ∈ A.map (code R) ∧ e.weight ≤ tol := by
  obtain ⟨ha,cheap⟩ := designated_spec (decode_mem hx)
  refine ⟨link_mem G hx (List.idxOf_lt_length_of_mem (sub ha)),rfl,
    List.mem_map_of_mem ha,?_⟩
  simp only [shortLink,link,decode_code (sub ha)]
  exact cheap

structure Ready (H : Graph) (k : Nat) (t : Tree) (tol : Rat) (r : Nat) (A : List Nat) : Prop where
  connected : Connected H
  capacity : k ≤ H.n
  optimal : Optimal H k t
  distinct : (r :: A).Nodup
  fixed : (r :: A) ⊆ t.vertices
  short : ∀ v < H.n, ∃ e ∈ H.edges, e.u = v ∧ e.v ∈ r :: A ∧ e.weight ≤ tol
  paths : ∀ i : Input, i.root = r → i.required = A → Nonempty (Skeleton i t.edges)

theorem prepare (conn : Connected G) (opt : Optimal G k t) (nd : (r :: A).Nodup)
    (inc : (r :: A) ⊆ t.vertices)
    (cover : ∀ v ∈ t.vertices, Near (distances G conn) tol (r :: A) v)
    (sk : ∀ i : Input, i.root = r → i.required = A → Nonempty (Skeleton i t.edges)) :
    let R := retained G tol (r :: A)
    Ready (closure G R) k (liftTree G R t) tol (code R r) (A.map (code R)) ∧
    (liftTree G R t).cost = t.cost := by
  let R := retained G tol (r :: A)
  have sub : t.vertices ⊆ R := retained_cover conn opt.1.tree inc cover
  have fixed : (r :: A) ⊆ R := List.Subset.trans inc sub
  obtain ⟨best,cost⟩ := lift_optimal conn (region G tol (r :: A)) opt sub
  have cap : k ≤ R.length := by rw [← opt.1.quota]; exact length_subset opt.1.tree.distinct sub
  have pos : 0 < R.length := by have := opt.1.quota; have := opt.1.tree.count; omega
  refine ⟨⟨closure_connected G pos,cap,best,
    nodup_map_inverse nd (fun _ h => decode_code (fixed h)),?_,?_,?_⟩,cost⟩
  · change (r :: A).map (code R) ⊆ t.vertices.map (code R)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem (inc hx)
  · intro x hx
    exact ⟨_,shortLink_spec fixed hx⟩
  · intro j root required
    let i : Input := ⟨G,r,opt.1.tree.valid _ (inc List.mem_cons_self),A,j.price,j.priceNonneg⟩
    obtain ⟨s⟩ := sk i rfl rfl
    refine ⟨liftSkeleton G R s root ?_⟩
    simp only [Input.fixed,root,required,i,List.map_cons,R]

end KMST.Metric
