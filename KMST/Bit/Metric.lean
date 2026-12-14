import KMST.Bit.Grid

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.Bit
open KMST.Test Poly

theorem edge_poly : Poly edgeBits :=
  let a := input.add (fixed 1)
  (a.add a).add ((fixed 2).mul (metric_poly.add (fixed 1)))

theorem encoded_poly : Poly encoded :=
  (((input.add (fixed 1)).add (fixed 1)).add ((input.pow 2).add (fixed 1))).add
    (edge_poly.mul (input.pow 2))

theorem grid_length_poly : Poly gridLength :=
  ((fixed period).add ((fixed 3).mul encoded_poly)).add (fixed 2)

theorem grid_width_poly : Poly gridWidth :=
  let a := fixed period
  let p := (a.add (a.mul grid_length_poly)).add a
  let c := fixed baseBits
  let l := c.mul encoded_poly
  (fixed (storage (4*multiplier))).add ((((c.add l).add l).add (c.mul a)).add (c.mul p))

theorem route_poly : Poly routeBits :=
  let a := (((grid_width_poly.add input).add (fixed 2)).add input).add (fixed 1)
  (account_poly.add (fixed (storage reward))).add (a.mul grid_length_poly)

theorem arc_poly : Poly arcLimit :=
  (input.pow 2).add (grid_length_poly.mul (input.pow 2))

def routeLists (k N : Nat) := states N k * (capacity N k + 1)
def testLists (k N : Nat) := N * (N+1)^k
def steinerLists (k N : Nat) := (N*N+1)^(2*(k+2))

theorem list_poly (k : Nat) : Poly (fun N => routeLists k N + testLists k N + steinerLists k N) :=
  let a := input.mul ((input.add (fixed 1)).pow k)
  let b := (input.mul a).add (fixed 1)
  (((b.pow window).mul b).add a).add (((input.mul input).add (fixed 1)).pow (2*(k+2)))

theorem list_caps {N : Nat} {G : Graph} (le : G.n ≤ N) (q : Scale) (k : Nat)
    (eq : q.cap = k) :
    (groups q G).length ≤ testLists k N ∧
    (∀ y n, ((layers q G y n).flatMap (prepend q G)).length ≤ routeLists k N) ∧
    ∀ r (us : List Nat), us.length ≤ k+2 → (candidates G r us).length ≤ steinerLists k N := by
  subst k
  have a := Nat.mul_le_mul le (Nat.pow_le_pow_left (Nat.succ_le_succ le) q.cap)
  have b := Nat.succ_le_succ (Nat.mul_le_mul le a)
  refine ⟨Nat.le_trans (groups_size q G) a,fun y n => Nat.le_trans
    (transitions_bound q G y n) (Nat.mul_le_mul (Nat.pow_le_pow_left b window) b),?_⟩
  intro r us len
  refine Nat.le_trans (candidates_size G r us) (Nat.le_trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul le le)) _) ?_)
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _ len)

theorem grid_cap {n p t : Nat} {a : Slot} (ha : a ∈ grid n p t) :
    a.cap = gridCap p := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  rfl

def metricBound (k N : Nat) := routeBits N + arcLimit N + gridLength N +
  (routeLists k N + testLists k N + steinerLists k N)

theorem metric_poly_bound (k : Nat) : Poly (metricBound k) :=
  ((route_poly.add arc_poly).add grid_length_poly).add (list_poly k)

def Controlled (N M : Nat) (i : Growth.Input) (h : PrizeFlow.Labels) :=
  ∀ t < period, ∀ xs : List Slot, xs <+: grid (precision i.G) period t →
    let G := afterSlots i.root h xs i.G
    xs.length ≤ M ∧ G.n ≤ N ∧ G.edges.length ≤ M ∧
    (∀ e ∈ G.oriented, Small M e.weight) ∧
    ∀ a ∈ grid (precision i.G) period t,
      let q := a.scale i.root h
      (groups q G).length ≤ M ∧
      (∀ y j, ((layers q G y j).flatMap (prepend q G)).length ≤ M) ∧
      ∀ r (us : List Nat), us.length ≤ q.cap+2 → (candidates G r us).length ≤ M

theorem controlled {N M : Nat} {i : Growth.Input} {d : Nat} {h : PrizeFlow.Labels}
    (src : Source N i) (conn : Connected i.G) (pos : 0 < d) (cap : d ≤ 2^accountBits N)
    (edges : ∀ e ∈ i.G.edges, On d (accountBits N) e.weight)
    (values : ∀ v, On d (accountBits N) (h v)) (le : metricBound (gridCap period) N ≤ M) :
    Controlled N M i h := by
  obtain ⟨b,first⟩ := metric_start pos cap edges values
  unfold metricBound at le
  intro t ht xs sub G
  have len := (grid_bounds src ht sub).1
  obtain ⟨num,size,f,fit⟩ := route_size src conn ht sub first
  refine ⟨Nat.le_trans len (by omega),num,Nat.le_trans size (by omega),
    fun _ he => ((fit.cost _ he).small fit.pos fit.cap).mono (by omega),?_⟩
  intro a ha q
  have same : q.cap = gridCap period := grid_cap ha
  obtain ⟨groups,transitions,cands⟩ := list_caps num q _ same
  refine ⟨Nat.le_trans groups (by omega),fun y j => Nat.le_trans (transitions y j) (by omega),?_⟩
  intro r us small
  rw [same] at small
  exact Nat.le_trans (cands r us small) (by omega)

theorem metric_controls :
    ∃ K e, ∀ N (i : Growth.Input), Source N i → Small (priceBits N) i.price →
      PrizeFlow.Oracle metricTest i →
      ∀ m ≤ PrizeFlow.limit i.G.n,
      let s := snapshot i metricTest m
      let M := Driver.envelope K e N
      ∀ w ∈ s.data.rows, Controlled N M i w.item.prior ∧ Controlled N M i w.item.labels := by
  obtain ⟨K,e,le⟩ := metric_poly_bound (gridCap period)
  refine ⟨K,e,?_⟩
  intro N i src price oracle m hm s M w hw
  obtain ⟨len,ready,_,d,fit⟩ := execution_fit src price oracle hm
  have bound : ledgerBits N ≤ accountBits N := by unfold accountBits;omega
  have now := fit.mono bound
  have al := ready.ok.aligned _ hw
  have labels (v : Nat) : On d (accountBits N) (w.item.labels v) :=
    (fit.labels (Nat.le_trans len (pad_time N)) al v).mono (Nat.le_succ _)
  exact ⟨controlled src oracle.conn now.pos now.bound now.edges (now.prior w hw) (le _),
    controlled src oracle.conn now.pos now.bound now.edges labels (le _)⟩

end KMST.Bit
