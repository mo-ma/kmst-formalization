import KMST.Boost.Seed

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

open Param
variable {j : Input} {u v U : Rat}

/-- The ordinary graph at the first nonzero threshold price. -/
structure Opening (i : Input) (B : Rat) (k : Nat) : Prop extends Setup i B k where
  room : k ≤ i.G.n
  paid : First.value i k = threshold B
  small : size i < k
  low : 0 < i.price
  high : i.price ≤ upper B

def relative (i j : Input) := j.price/i.price-1

structure Later (i j : Input) (v : Rat) : Prop where
  repriced : ∃ p : Search.Form, ∃ x, j = point i p x
  nn : 0 ≤ v
  price : j.price = (1+v)*i.price

theorem Later.same (i : Input) : Later i i 0 :=
  ⟨⟨_,_,(Sweep.atZero i 0).symm⟩,Rat.le_refl,by grind⟩

theorem Later.setup (h : Later i j v) (s : Setup i B k) : Setup j B k := by
  obtain ⟨p,x,rfl⟩ := h.repriced
  exact s.atPoint p x

theorem Later.output (h : Later i j v) (s : Output j B k t) : Output i B k t := by
  obtain ⟨p,x,rfl⟩ := h.repriced
  exact s.back

theorem Later.parts (h : Later i j v) (B : Rat) (t : Tree) : pieces j B t = pieces i B t := by
  obtain ⟨p,x,rfl⟩ := h.repriced
  exact Second.pieces_at i B t p x

theorem Later.builds (h : Later i j v) (s : Builds i.G t.vertices t.edges) :
    Builds j.G t.vertices t.edges := by
  obtain ⟨p,x,rfl⟩ := h.repriced
  exact s

theorem Later.relative_eq (h : Later i j v) (pos : 0 < i.price) : relative i j = v := by
  have eq : j.price/i.price*i.price = j.price := Rat.div_mul_cancel (by grind)
  have := h.price
  unfold relative
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ pos <;> grind

theorem Opening.window (o : Opening i B k) (hi : i.price ≤ U)
    (nonneg : 0 ≤ x) (cap : x ≤ 1) :
    Later i (Sweep.atTime i U x) (relative i (Sweep.atTime i U x)) := by
  have lo := (Sweep.interval hi nonneg cap).1
  have nz : i.price ≠ 0 := by have := o.low;grind
  refine ⟨⟨_,_,rfl⟩,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ o.low
    unfold relative
    have := Rat.div_mul_cancel (a := (Sweep.atTime i U x).price) nz
    grind
  · unfold relative
    rw [show ∀ a : Rat, 1+(a-1) = a by intro;grind,Rat.div_mul_cancel nz]

def raised (i : Input) (v : Rat) := Sweep.atTime i ((1+v)*i.price) 1

theorem price_up (i : Input) (nn : 0 ≤ v) : i.price ≤ (1+v)*i.price := by
  have := Rat.mul_nonneg nn i.priceNonneg
  grind

theorem raised_later (i : Input) (nn : 0 ≤ v) : Later i (raised i v) v :=
  ⟨⟨_,_,rfl⟩,nn,Sweep.atOne (price_up i nn)⟩

theorem Opening.end_high (o : Opening i B k) (ps : List Parcel) :
    k ≤ size (start (Sweep.atTime i (upper B) 1) k B ps) := by
  let u := Sweep.atTime i (upper B) 1
  have high : rho explicit B < u.price := by
    rw [show u.price = upper B from Sweep.atOne o.high]
    exact cap_above (B := B)
      ⟨Rat.le_of_lt o.pos,Rat.le_refl,by
        have := Rat.mul_pos parameters_valid.etaLo o.pos;grind⟩ o.pos
  have sh : Short u (rho explicit B) := o.short
  unfold start size
  split
  · rw [(high_prune (i := enabled u ps) (Purchase.short sh _ _ _) high).2]
    exact o.room
  · rw [(high_prune sh high).2]
    exact o.room

end KMST.Boost
