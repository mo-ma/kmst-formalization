import KMST.Test.Branch

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

structure Stem (q : Scale) (G : Graph) (v y : Nat) (vs : List Nat) (p : Stub) (bs : Chain) :
    Prop extends Sound q G v p where
  endpt : y < G.n
  route : bs ⊆ blocks q G
  nd : (p.labels ++ ids bs).Nodup
  sub : p.labels ++ ids bs ⊆ vs

def stemCost (q : Scale) (G : Graph) (y : Nat) (p : Stub) (bs : Chain) :=
  p.net q + fare q G y bs p.tip

variable {q : Scale} {G : Graph} {vs : List Nat} {p : Stub} {bs : Chain} {v y : Nat}

theorem same_distance (conn : Connected G) (hv : v < G.n) : Metric.distance G v v = 0 := by
  have := (Metric.distances G conn).self v
  simpa only [Metric.distances,hv,and_self,if_true] using this

theorem empty_stem (q : Scale) (hv : v < G.n) (vs : List Nat) :
    Stem q G v v vs (blank v) [] :=
  ⟨blank_ok q hv,hv,by simp,by simp [blank,ids],by simp [blank,ids]⟩

theorem empty_cost (q : Scale) (conn : Connected G) (hv : v < G.n) :
    stemCost q G v (blank v) [] = 0 := by
  rw [stemCost,blank_net,Rat.zero_add,fare];exact same_distance conn hv

private theorem close_le {a b c d e f g l : Rat}
    (step : a ≤ 4*l + b) (move : b ≤ c + d)
    (travel : c ≤ e) (credit : f ≤ 2*g) (light : g < l) :
    a ≤ 6*l + (e-f+d) := by grind

theorem Stem.link_le (s : Stem q G v y vs p bs) (fail : Failed q G)
    (light : p.weight q < threshold q) :
    (link q G v y).weight ≤ 6*threshold q + stemCost q G y p bs := by
  have nd := (List.nodup_append.mp s.nd).2.1
  have r := relaxed_of_nd s.route nd
  have travel : Metric.distance G v p.tip ≤ total Edge.weight p.edges := by
    obtain ⟨b,sub,le⟩ := connect_spec s.root s.input
      (us := [v,p.tip]) (by
        intro S start closed u hu
        have h := s.span S start closed _ List.mem_cons_self
        have h' := start _ List.mem_cons_self
        simp at hu;grind)
    exact Rat.le_trans (diameter fail.conn b (sub List.mem_cons_self)
      (sub (List.mem_cons_of_mem _ List.mem_cons_self))) le
  exact close_le (fail.offer s.route nd v y) (r.move fail.conn s.root s.tip s.endpt) travel
    (Rat.mul_le_mul_of_nonneg_right reward_le (s.good.nonnegative fail.ok.1)) light

theorem Stem.loss (s : Stem q G v y vs p bs) (fail : Failed q G)
    (light : p.weight q < threshold q) :
    0 ≤ stemCost q G y p bs + 2*threshold q := by
  have le := Rat.mul_le_mul_of_nonneg_right reward_le (s.good.nonnegative fail.ok.1)
  have nn := fail.nonneg (relaxed_of_nd s.route (List.nodup_append.mp s.nd).2.1) p.tip y
  have base : 0 ≤ total Edge.weight p.edges := Tree.nonneg ⟨[],p.edges⟩
  exact (show ∀ a b c d l : Rat, b ≤ 2*c → 0 ≤ d → 0 ≤ a → c < l →
    0 ≤ a-b+d+2*l by intros;grind) _ _ _ _ _ le nn base light

theorem Stem.close (s : Stem q G v y vs p bs) (fail : Failed q G)
    (hi : p.weight q ≤ 2*threshold q) :
    ∃ a cs, Stem q G v y vs a cs ∧ a.weight q < threshold q ∧
      stemCost q G y a cs ≤ stemCost q G y p bs := by
  by_cases small : p.weight q < threshold q
  · exact ⟨p,bs,s,small,Rat.le_refl⟩
  let a : Block := ⟨v,p.tip,p.labels⟩
  have ha : a ∈ blocks q G := block_cover fail.ok s.root s.tip s.good (unless_lt small) hi
  have price : (a.tree G).cost ≤ total Edge.weight p.edges := by
    apply steiner_compare fail.conn List.mem_cons_self (block_valid ha) s.input
    intro S start closed u hu
    rcases List.mem_cons.mp hu with eq|h
    · rw [eq];exact start _ List.mem_cons_self
    · exact s.span S start closed u h
  refine ⟨blank v,a :: bs,⟨blank_ok q s.root,s.endpt,List.cons_subset.mpr ⟨ha,s.route⟩,
    s.nd,s.sub⟩,fail.ok.1.pos,?_⟩
  rw [stemCost,blank_net,Rat.zero_add,fare]
  change Metric.distance G v v + a.price q G + fare q G y bs p.tip ≤ _
  rw [same_distance fail.conn s.root,Rat.zero_add]
  exact (show ∀ b c d e : Rat, b ≤ c → b-d+e ≤ c-d+e by intros;grind)
    _ _ _ _ price

end KMST.Test
