import KMST.Boost.Comparison

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

theorem Comparison.late (c : Comparison i O vs P Q) (h : Instance i B k O) :
    avoid i k vs + i.price*((extra i O.vertices vs).length:Rat) +
      mass (run i).trace (meets i O.vertices) + total Edge.weight P ≤ 2*O.cost := by
  obtain ⟨sk⟩ := h.ready.paths i rfl rfl
  have tree := h.ready.optimal.1
  have late := late_bound (run_spec i).1.dual vs h.ready.fixed tree.tree.valid tree.tree.distinct
  rw [tree.quota] at late
  have cap := capacity tree.tree h.ready.fixed sk c.divided c.minimal
  have price : O.cost = total Edge.weight P + total Edge.weight Q :=
    (total_perm Edge.weight c.divided).trans (total_append _ _ _)
  unfold avoid First.value
  grind

theorem Comparison.raw (c : Comparison i O vs P Q) (h : Instance i B k O) (l : Later i j v) :
    avoid j k vs + (1+v)*mass (run i).trace (assigned i (extra i O.vertices vs)) +
      mass (run j).trace (meets j O.vertices) + total Edge.weight P ≤ 2*unitCost B := by
  have later := l.instanceAt h
  have late : avoid j k vs + j.price*((extra i O.vertices vs).length:Rat) +
      mass (run j).trace (meets j O.vertices) + total Edge.weight P ≤ 2*O.cost := by
    obtain ⟨p,x,rfl⟩ := l.repriced
    have c' : Comparison (Param.point i p x) O vs P Q := ⟨c.divided,c.minimal⟩
    exact c'.late later
  have outside_bound := assigned_funds (run_spec i).1.dual (us := extra i O.vertices vs) (by
    intro w hw
    obtain ⟨index,_,out⟩ := (extra_spec _ _ _ _).mp hw
    exact ⟨index,fun f => out (h.ready.fixed f)⟩)
  have := Rat.mul_le_mul_of_nonneg_left outside_bound (show 0 ≤ 1+v by have := l.nn;grind)
  rw [l.price] at late
  have high : O.cost ≤ unitCost B := h.guess.above
  grind

private theorem divide {D f p m s v : Rat} (pos : 0 < D)
    (le : f+(1+v)*m+s+p ≤ 2*D) :
    f/D + (1+v)*(m/D) + s/D + p/D ≤ 2 := by
  have eq (a : Rat) : a/D*D = a := Rat.div_mul_cancel (by grind)
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.add_mul,Rat.add_mul,Rat.add_mul,Rat.mul_assoc (1+v),eq,eq,eq,eq]
  exact le

theorem X_delta (h : Setup i B k) (O : Tree) :
    X i k B + a + delta i k B O = mass (run i).trace (meets i O.vertices)/unitCost B := by
  let m := mass (run i).trace (meets i O.vertices)
  have eq (x : Rat) : x/unitCost B*unitCost B=x := Rat.div_mul_cancel
    (by have := h.unit;grind)
  have := eq (excess i k B)
  have := eq (m-First.value i k)
  have := eq m
  have := show threshold B = a*unitCost B from rfl
  unfold X delta
  unfold excess m at *
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ h.unit <;> grind

theorem Comparison.strong (c : Comparison i O vs P Q) (h : Instance i B k O)
    (l : Later i j v) :
    left j k B vs ≤ a+W (weight (reserve i B))-X j k B-collected i B vs -
      92/100*slack i B O vs P - v*missing i B O vs - delta j k B O := by
  have cap := divide h.setup.unit (c.raw h l)
  rw [← X_delta (l.setup h.setup)] at cap
  change left j k B vs + (1+v)*missing i B O vs + (X j k B + a + delta j k B O) +
    total Edge.weight P/unitCost B ≤ 2 at cap
  have := h.setup.reserve_nn
  have := c.early h
  unfold W a weight slack at *
  grind

theorem Instance.transport (h : Instance i B k O) (l : Later i j v)
    (tree : Builds i.G t.vertices t.edges) :
    F j k B (pieces j B t) ≤ a+W (weight (reserve i B))-X j k B-(quote i B t).credit := by
  obtain ⟨P,Q,c⟩ := h.compare t.vertices
  rw [(l.setup h.setup).parcels (l.builds tree)]
  have := c.strong h l
  have := c.early h
  have := (l.instanceAt h).delta_nn
  have n : 0 ≤ missing i B O t.vertices := h.setup.funds_nn _
  have := Rat.mul_nonneg l.nn n
  change left j k B t.vertices ≤ _ - collected i B t.vertices
  grind

end KMST.Boost
