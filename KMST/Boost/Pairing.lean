import KMST.Boost.Settle

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {ν v u j z : Rat} {l r' : Endpoint Tree} {check : Rat → Offer Tree → Prop}

/-- A retained response evaluated in the graph at increment v. -/
structure Realizes (i : Input) (k : Nat) (B v : Rat) (o : Offer Tree) : Prop where
  tree : Builds i.G o.data.vertices o.data.edges
  bill_eq : bill B (pieces i B o.data) = o.bill
  scaling : F i k B (pieces i B o.data) ≤ (1+v)*(a-o.credit)

def increment (ν : Rat) (l : Endpoint Tree) :=
  choice l.offer.credit (weight ν) l.premium

theorem Ends.affordable (e : Ends ν check l r') (nn : 0 ≤ ν)
    (z : weight ν < 18/1000) (gap : r'.premium-l.premium ≤ tol)
    (sm : Realizes i k B v l.offer) (cap : v ≤ increment ν l) :
    F i k B (pieces i B l.offer.data)+bill B (pieces i B l.offer.data) ≤ a := by
  have p := e.pair z gap
  have high := Rat.le_trans (benefit_floor (j := l.offer.credit) nn
    (Rat.le_trans e.le e.hi)) e.left.benefit
  have le := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right cap (Rat.le_of_lt p.r.1))
    p.choose.cap
  have := sm.scaling
  rw [sm.bill_eq]
  unfold R at le
  grind

theorem Ends.negative (e : Ends ν check l r') (nn : 0 ≤ ν)
    (z : weight ν < 18/1000) (gap : r'.premium-l.premium ≤ tol)
    (lg : Realizes i k B (increment ν l) r'.offer) :
    F i k B (pieces i B r'.offer.data) < 0 := by
  have p := e.pair z gap
  have pos := p.gw.1
  have gain := Rat.le_trans (benefit_floor nn e.hi) e.right.benefit
  have bad := e.large_negative
  have neg : a-r'.offer.credit < 0 :=
    Rat.lt_of_mul_lt_mul_left (by unfold S R at gain;grind) (Rat.le_of_lt e.pos)
  have le : r'.premium ≤ increment ν l := p.choose.lower
  have := Rat.mul_lt_mul_of_pos_left neg
    (show 0 < 1+increment ν l by have := e.pos;grind)
  have := lg.scaling
  grind

theorem Realizes.gain {o : Offer Tree} (h : Setup i B k) (this₀ : Realizes i k B v o) :
    X i k B + (o.credit-o.bill) + v*(o.credit-a) ≤
      Boost.gain i (pieces i B o.data)/unitCost B := by
  rw [h.identity,this₀.bill_eq]
  have := this₀.scaling
  grind

theorem Ends.large_gain (e : Ends ν check l r') (nn : 0 ≤ ν)
    (z : weight ν < 18/1000) (gap : r'.premium-l.premium ≤ tol)
    (h : Setup i B k) (lg : Realizes i k B (increment ν l) r'.offer) :
    G (weight ν)*increment ν l ≤ r'.premium*
      (gain i (pieces i B r'.offer.data)/unitCost B-X i k B) := by
  have p := e.pair z gap
  have premium := Rat.le_trans (benefit_floor nn e.hi) e.right.benefit
  unfold S R at premium
  exact Boost.large_gain p p.choose e.large_negative (by grind) (lg.gain h)

def filtered (i : Input) (k : Nat) (B ν v : Rat) (o : Offer Tree) :=
  F i k B (pieces i B o.data) ≤ a + W (weight ν) - X i k B -
    o.credit - rate v*N o.credit

def finalExchange (i : Input) (k : Nat) (B : Rat) (l r : Endpoint Tree) :=
  settle i k B (pieces i B l.offer.data) (pieces i B r.offer.data)

theorem Ends.settle (e : Ends ν check l r') (nn : 0 ≤ ν)
    (z : weight ν < 18/1000) (gap : r'.premium-l.premium ≤ tol)
    (h : Setup i B k) (sm : Realizes i k B (increment ν l) l.offer)
    (lg : Realizes i k B (increment ν l) r'.offer)
    (low : size (start i k B (pieces i B l.offer.data)) < k)
    (last : 0 < X i k B → filtered i k B ν (increment ν l) l.offer) :
    Output i B k (finalExchange i k B l r') := by
  have p := e.pair z gap
  have left := e.affordable nn z gap sm Rat.le_refl
  have neg := e.negative nn z gap lg
  have gr := e.large_gain nn z gap h lg
  have vp : 0 < increment ν l := by
    have le : r'.premium ≤ increment ν l := p.choose.lower
    have := e.pos
    grind
  have pos := Rat.mul_pos (show 0 < G (weight ν) by have := p.gw.1;grind) vp
  have lt : X i k B < gain i (pieces i B r'.offer.data)/unitCost B :=
    Rat.lt_of_mul_lt_mul_left (by grind) (Rat.le_of_lt e.pos)
  have right : F i k B (pieces i B r'.offer.data)+bill B (pieces i B r'.offer.data) ≤ a := by
    rw [h.identity] at lt
    grind
  refine h.settle (h.safe sm.tree) (h.safe lg.tree)
    (pieces_owned sm.tree h.short h.hpos) (pieces_owned lg.tree h.short h.hpos)
    low neg left right ?_
  intro xp
  have ben := Rat.le_trans (benefit_floor nn (Rat.le_trans e.le e.hi)) e.left.benefit
  have full := last xp
  unfold filtered rate at full
  apply p.choose.exchange p xp _ _ _ gr
  · rw [sm.bill_eq];grind
  · rw [h.identity,sm.bill_eq]
    have := sm.scaling
    unfold increment R at *
    grind
  · rw [h.identity,sm.bill_eq]
    unfold increment at *
    grind

end KMST.Boost
