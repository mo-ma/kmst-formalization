import KMST.Boost.Candidate
import KMST.Boost.Prices
import KMST.Second.Driver

/-! Restoring a candidate to the original graph, checking it, and choosing
the cheapest accepted candidate. Every guess has its own query count. -/
namespace KMST.Boost
open Growth Driver First
set_option autoImplicit false
local instance : Tuning := numerical

def handle (prize : Propose) (predict : Predict) (G : Graph) (k : Nat) :
    Key → Option Tree × Nat
  | (_,[]) => (none,0)
  | (B,r::A) =>
    let R := regionOf G (B,r::A)
    let H := Metric.closure G R
    let v := Metric.code R r
    if valid : v < H.n then
      let i := base H v (A.map (Metric.code R)) valid
      let out := candidate prize predict i B k
      (some (Metric.restore G R k out.1),out.2)
    else (none,0)

def guesses (G : Graph) (k : Nat) :=
  (prices G k).flatMap fun B => (tuples G.n limit).map (Prod.mk B)

theorem included_price {G : Graph} {k : Nat} {B : Rat} {A : List Nat}
    (hb : B ∈ prices G k) (small : A.length ≤ limit) (valid : ∀ v ∈ A, v < G.n) :
    (B,A) ∈ guesses G k := by
  unfold guesses
  exact List.mem_flatMap.mpr ⟨B,hb,List.mem_map.mpr ⟨A,tuples_cover A small valid,rfl⟩⟩

def candidates (prize : Propose) (predict : Predict) (G : Graph) (k : Nat) :=
  ((guesses G k).filterMap (fun g => (handle prize predict G k g).1)).filter (checkTree G k)

def solve (prize : Propose) (predict : Predict) (G : Graph) (k : Nat) :=
  (choose (Seed.initial G k) (candidates prize predict G k)).1

variable {G : Graph} {k : Nat} {O : Tree} {prize : Propose} {predict : Predict}

theorem calls (prize : Propose) (predict : Predict) (G : Graph) (k : Nat) (g : Key) :
    (handle prize predict G k g).2 ≤ 28 := by
  obtain ⟨B,_|⟨r,A⟩⟩ := g
  · exact Nat.zero_le _
  rw [handle]
  split
  · exact candidate_calls _ _ _ _ _
  · exact Nat.zero_le _

theorem coverage (req : Requirements prize predict) (conn : Connected G)
    (pos : 0 < k) (cap : k ≤ G.n) (opt : Optimal G k O) :
    ∃ t ∈ Seed.initial G k :: candidates prize predict G k, 100000*t.cost ≤ 193135*O.cost := by
  by_cases h : O.cost = 0
  · exact ⟨Seed.initial G k,List.mem_cons_self,by rw [Seed.zero pos opt.1 h,h];grind⟩
  have hp : 0 < O.cost := by have := O.nonneg;grind
  obtain ⟨B,hb,g⟩ := prices_cover conn pos cap opt hp
  obtain ⟨r,A,gg,small,_⟩ := good_guess (Metric.distances G conn) opt.1 hp g
  obtain ⟨ready,cost⟩ := Metric.prepare conn opt gg.1 gg.2.1 gg.2.2.1 gg.2.2.2
  let R := regionOf G (B,r::A)
  let H := Metric.closure G R
  have hr : Metric.code R r < H.n := ready.optimal.1.tree.valid _ (ready.fixed List.mem_cons_self)
  let i := base H (Metric.code R r) (A.map (Metric.code R)) hr
  have inst : Instance i B k _ := ⟨ready,Second.complete G R,by rw [cost];exact g,
    by rw [cost];exact hp,pos⟩
  let out := candidate prize predict i B k
  obtain ⟨⟨m,le,tree⟩,bound⟩ := candidate_spec inst req
  obtain ⟨ft,lt⟩ := Metric.restore_spec conn (Metric.region G _ _) tree pos le
  let t := Metric.restore G R k out.1
  have eq : (handle prize predict G k (B,r::A)).1 = some t := by rw [handle,dif_pos hr]
  have valid : ∀ v ∈ r::A, v < G.n := fun v hv => opt.1.tree.valid v (gg.2.1 hv)
  refine ⟨t,List.mem_cons_of_mem _ (List.mem_filter.mpr
    ⟨List.mem_filterMap.mpr ⟨(B,r::A),included_price hb small valid,eq⟩,checkTree_iff.mpr ft⟩),?_⟩
  have edge : t.cost ≤ out.1.cost := lt
  have paid : 100000*out.1.cost ≤ 193135*B := bound
  have := g.below
  grind

def Guarantee (G : Graph) (k : Nat) (t : Tree) :=
  Feasible G k t ∧ ∀ y, Feasible G k y → 100000*t.cost ≤ 193135*y.cost

private theorem cheapest_valid {xs : List Tree} {t : Tree} (c : Connected G)
    (p : 0 < k) (b : k ≤ G.n) (opt : Optimal G k O)
    (mem : t ∈ Seed.initial G k :: xs.filter (checkTree G k))
    (cost : 100000*t.cost ≤ 193135*O.cost) :
    Guarantee G k (choose (Seed.initial G k) (xs.filter (checkTree G k))).1 := by
  obtain ⟨ok,best,_⟩ := choose_spec (Seed.initial G k) (xs.filter (checkTree G k))
  refine ⟨?_,?_⟩
  · rcases List.mem_cons.mp ok with eq|inside
    · rw [eq];exact Seed.feasible c p b
    · exact checkTree_iff.mp (List.mem_filter.mp inside).2
  · intro y hy
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (best t mem) (by decide +kernel))
      (Rat.le_trans cost (Rat.mul_le_mul_of_nonneg_left (opt.2 y hy) (by decide +kernel)))

theorem approximation (req : Requirements prize predict) (conn : Connected G)
    (pos : 0 < k) (cap : k ≤ G.n) :
    Guarantee G k (solve prize predict G k) := by
  obtain ⟨O,opt⟩ := exists_optimal conn pos cap
  obtain ⟨t,mem,cost⟩ := coverage req conn pos cap opt
  exact cheapest_valid (xs := (guesses G k).filterMap (fun g => (handle prize predict G k g).1))
    conn pos cap opt mem cost

end KMST.Boost
