import KMST.Bit.Routes

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.Bit
open KMST.Test

variable {N p j n t m k : Nat} {i : Growth.Input} {a : Slot}

theorem append_bits (xs ys : List Nat) : bits (xs ++ ys) = bits xs + bits ys := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih => rw [List.cons_append,bits,ih,bits];omega

def edgeBits (N : Nat) := N+1+(N+1)+2*(metricBits N+1)
def encoded (N : Nat) := (N+1) + 1 + (N^2+1) + edgeBits N * N^2

theorem Source.encoding (src : Source N i) : precision i.G ≤ encoded N := by
  have cost (e : Edge) (he : e ∈ i.G.edges) : bits e.encode ≤ edgeBits N := by
    have ⟨l,r⟩ := i.G.endpoints _ he
    have left := Nat.le_trans (Nat.log2_le_self e.u) (Nat.le_trans (Nat.le_of_lt l) src.vertices)
    have right := Nat.le_trans (Nat.log2_le_self e.v) (Nat.le_trans (Nat.le_of_lt r) src.vertices)
    have h := (src.edges e he).width
    simp only [Edge.encode,bits,edgeBits]
    unfold Param.width at h;omega
  have aux (es : List Edge) (sub : es ⊆ i.G.edges) :
      bits (es.flatMap Edge.encode) ≤ edgeBits N * es.length := by
    induction es with
    | nil => simp [bits]
    | cons e es ih =>
      obtain ⟨h,hs⟩ := List.cons_subset.mp sub
      rw [List.flatMap_cons,append_bits,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add (ih hs) (cost e h)
  have le := Nat.le_trans (aux _ (List.Subset.refl _)) (Nat.mul_le_mul_left _ src.length)
  have := Nat.le_trans (Nat.log2_le_self i.G.n) src.vertices
  have := Nat.le_trans (Nat.log2_le_self i.G.edges.length) src.length
  simp only [precision,Graph.encode,bits,Nat.log2_zero,encoded]
  omega

def baseBits := storage base

theorem base_size : Small baseBits base := stored _

theorem level_size (n p j : Nat) :
    Small (baseBits+baseBits*n+baseBits*n+baseBits*p+baseBits*j) (level n p j) :=
  ((((base_size.mul (base_size.pow n)).mul (base_size.pow n)).inv.mul (base_size.pow p).inv).mul
    (base_size.pow j))

def slotsLimit (p m : Nat) := p+3*m+2
def maxIndex (p m : Nat) := p+p*slotsLimit p m+p
def feeBits (p m : Nat) := (storage (4*multiplier)) + (baseBits+baseBits*m+baseBits*m+baseBits*p+baseBits*maxIndex p m)

theorem index_le (h : n ≤ m) (ht : t < p) (hk : k < topIndex n p / p + 1) :
    t+p*k+(p-1) ≤ maxIndex p m := by
  have le : k ≤ slotsLimit p m := by
    have := Nat.div_le_self (topIndex n p) p
    unfold slotsLimit topIndex at *;omega
  have := Nat.mul_le_mul_left p le
  unfold maxIndex;omega

theorem grid_width (le : n ≤ m) (ht : t < p) (ha : a ∈ grid n p t) :
    Small (feeBits p m) a.low ∧ Small (feeBits p m) a.high ∧
      ∀ r h, Small (feeBits p m) (fee (a.scale r h)) := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  have cap := index_le le ht (List.mem_range.mp hk)
  have low := level_size n p (t+p*k)
  have high := level_size n p (t+p*k+(p-1))
  have a := Nat.mul_le_mul_left baseBits le
  have b := Nat.mul_le_mul_left baseBits cap
  have c := Nat.mul_le_mul_left baseBits
    (Nat.le_trans (Nat.le_add_right (t+p*k) (p-1)) cap)
  refine ⟨low.mono (by unfold feeBits;omega),high.mono (by unfold feeBits;omega),?_⟩
  intro r h
  have fixed : Small (storage (4*multiplier)) (4*multiplier) := stored _
  rw [fee,KMST.Test.threshold,← Rat.mul_assoc]
  exact (fixed.mul high).mono (by unfold feeBits;omega)

theorem grid_capacity (p : Nat) : gridCap p ≤ 2^(4*resolution+radixNat*p) := by
  rw [gridCap,Nat.pow_add]
  refine Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) ?_
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by omega))

def afterSlots (r : Nat) (h : PrizeFlow.Labels) : List Slot → Graph → Graph
  | [],G => G
  | a::xs,G => afterSlots r h xs (change (a.scale r h) G)

theorem edges_change (q : Scale) (G : Graph) :
    (change q G).edges.length ≤ G.edges.length + G.n^2 := by
  rw [change,List.length_append,Nat.pow_two]
  apply Nat.add_le_add_left
  refine Nat.le_trans (flat_bound _ (n := G.n) ?_) ?_
  · intros;rw [List.length_map,List.length_range];exact Nat.le_refl _
  · rw [List.length_range];exact Nat.le_refl _

theorem after_size (r : Nat) (h : PrizeFlow.Labels) (xs : List Slot) (G : Graph) :
    (afterSlots r h xs G).n = G.n ∧
    (afterSlots r h xs G).edges.length ≤ G.edges.length + xs.length * G.n^2 := by
  induction xs generalizing G with
  | nil => simp [afterSlots]
  | cons a xs ih =>
    rw [afterSlots,List.length_cons,Nat.succ_mul]
    obtain ⟨eq,le⟩ := ih (change (a.scale r h) G)
    rw [show (change (a.scale r h) G).n = G.n from rfl] at le
    have := edges_change (a.scale r h) G
    exact ⟨eq,by omega⟩

theorem after_metric {d : Nat} {G : Graph} {h : PrizeFlow.Labels} (r : Nat)
    (fit : MetricFit G h d n) (conn : Connected G) (xs : List Slot)
    (fees : ∀ a ∈ xs, Small m (fee (a.scale r h))) :
    ∃ b, MetricFit (afterSlots r h xs G) h b (n + metricIncrease m G.n * xs.length) := by
  induction xs generalizing d n G with
  | nil => exact ⟨_,fit⟩
  | cons a xs ih =>
    obtain ⟨ha,tail⟩ := List.forall_mem_cons.mp fees
    obtain ⟨f,step⟩ := fit.change conn ha
    rw [afterSlots,List.length_cons,Nat.mul_succ,show
      n+(metricIncrease m G.n*xs.length+metricIncrease m G.n) =
        n+metricIncrease m G.n+metricIncrease m G.n*xs.length by omega]
    exact ih step (change_conn _ conn) tail

theorem metric_start {h : PrizeFlow.Labels} {G : Graph} {d : Nat}
    (pos : 0 < d) (cap : d ≤ 2^n)
    (edges : ∀ e ∈ G.edges, On d n e.weight) (labels : ∀ v, On d n (h v)) :
    ∃ b, MetricFit G h b (n+(storage reward)) := by
  have fixed : Small (storage reward) reward := stored _
  refine ⟨d*reward.den,Nat.mul_pos pos reward.den_pos,?_,?_,?_⟩
  · rw [Nat.pow_add];exact Nat.mul_le_mul cap fixed.2
  · intro e he
    rcases List.mem_append.mp he with orig|rev
    · exact (edges _ orig).widen fixed.2
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp rev
    exact (edges _ hf).widen fixed.2
  intro u
  rw [Rat.mul_comm];exact (labels u).mul (On.self fixed)

def gridLength (N : Nat) := slotsLimit period (encoded N)
def gridWidth (N : Nat) := feeBits period (encoded N)
def routeBits (N : Nat) := accountBits N+(storage reward)+metricIncrease (gridWidth N) N * gridLength N
def arcLimit (N : Nat) := N^2 + gridLength N * N^2

theorem grid_bounds {xs : List Slot} (src : Source N i) (ht : t < period)
    (sub : xs <+: grid (precision i.G) period t) :
    xs.length ≤ gridLength N ∧
    ∀ a ∈ xs, ∀ r h, Small (gridWidth N) (fee (a.scale r h)) := by
  have le := Nat.le_trans sub.length_le (grid_size _ _ _)
  refine ⟨Nat.le_trans le (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left 3 src.encoding) _) _),?_⟩
  intro a ha
  exact (grid_width src.encoding ht (sub.subset ha)).2.2

theorem route_size {xs : List Slot} {h : PrizeFlow.Labels} {d : Nat} (src : Source N i)
    (conn : Connected i.G) (ht : t < period) (sub : xs <+: grid (precision i.G) period t)
    (fit : MetricFit i.G h d (accountBits N+(storage reward))) :
    let G := afterSlots i.root h xs i.G
    G.n ≤ N ∧ G.edges.length ≤ arcLimit N ∧ ∃ b, MetricFit G h b (routeBits N) := by
  obtain ⟨len,fees⟩ := grid_bounds src ht sub
  obtain ⟨eq,arcs⟩ := after_size i.root h xs i.G
  obtain ⟨f,cost⟩ := after_metric i.root fit conn xs (fun _ hx => fees _ hx _ _)
  have cap : metricIncrease (gridWidth N) i.G.n ≤ metricIncrease (gridWidth N) N := by
    have := src.vertices;unfold metricIncrease;omega
  exact ⟨Nat.le_trans (Nat.le_of_eq eq) src.vertices,
    Nat.le_trans arcs (Nat.add_le_add src.length (Nat.mul_le_mul len (Nat.pow_le_pow_left src.vertices _))),
    f,cost.mono (Nat.add_le_add_left (Nat.mul_le_mul cap len) _)⟩

end KMST.Bit
