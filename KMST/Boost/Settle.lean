import KMST.Boost.Exchange
import KMST.Boost.Search
namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

def unitCost (B : Rat) := (1+η)*B
def F (i : Input) (k : Nat) (B : Rat) (ps : List Parcel) :=
  (First.value i k-credit i ps)/unitCost B
def bill (B : Rat) (ps : List Parcel) := total fee ps/unitCost B
def X (i : Input) (k : Nat) (B : Rat) := excess i k B/unitCost B

theorem Setup.unit (h : Setup i B k) : 0 < unitCost B :=
  Rat.mul_pos (by decide +kernel : 0 < 1+η) h.pos

theorem small_nonneg (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (low : size i < k) : 0 ≤ First.value i k := by
  have up : (pruned i).cost ≤ 2 * First.value i (size i) := ordinary_upper conn valid
  have nn := (pruned i).nonneg
  have le := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.sub_le_sub_left (Nat.le_of_lt low) i.G.n)) i.priceNonneg
  unfold First.value Growth.lower at *
  grind

theorem Setup.negative (h : Setup i B k) (sp : Safe i B ps) (lt : F i k B ps < 0) :
    k ≤ size (enabled i ps) := by
  have full : ∀ p ∈ ps++[], Linked i (rho explicit B) i.vertices p := by
    rw [List.append_nil]
    exact fun _ hp => (sp _ hp).1
  have conn := connected h.conn ps [] 0
  have bound := Augment.lower_bound (network_ext h.complete h.valid full 0) h.conn conn k
  change First.value (enabled i ps) k ≤ First.value i k-credit i ps at bound
  have bad := (Rat.div_lt_iff h.unit).mp lt
  apply Nat.le_of_not_lt
  intro small
  have nn := small_nonneg (i := enabled i ps) conn h.valid small
  grind

theorem Setup.identity (h : Setup i B k) (ps : List Parcel) :
    gain i ps/unitCost B = X i k B+a-F i k B ps-bill B ps := by
  have e (x : Rat) : x/unitCost B*unitCost B=x := Rat.div_mul_cancel
    (by have := h.unit;grind)
  have eq : threshold B = a*unitCost B := rfl
  unfold X F bill
  have ex := e (excess i k B)
  have f := e (First.value i k-credit i ps)
  have g := e (gain i ps)
  have b := e (total fee ps)
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ h.unit <;>
    unfold excess gain at * <;> grind

def start (i : Input) (k : Nat) (B : Rat) (ps : List Parcel) :=
  if threshold B ≤ First.value i k then enabled i ps else i

def settle (i : Input) (k : Nat) (B : Rat) (ps ds : List Parcel) : Tree :=
  if 0 < excess i k B then exchange i k B ps ds
  else if k ≤ size i then single i k ps
  else single i k ds

theorem Setup.settle (h : Setup i B k)
    (sp : Safe i B ps) (sd : Safe i B ds) (first : Owned i ps) (second : Owned i ds)
    (small : size (start i k B ps) < k) (neg : F i k B ds < 0)
    (paid : F i k B ps+bill B ps ≤ a) (payd : F i k B ds+bill B ds ≤ a)
    (switch : 0 < X i k B →
      Saddle (X i k B) (gain i ps/unitCost B) (gain i ds/unitCost B) (bill B ps)) :
    Output i B k (Boost.settle i k B ps ds) := by
  have hi := h.negative sd neg
  have enough {xs : List Parcel} (p : F i k B xs + bill B xs ≤ a) :
      excess i k B ≤ gain i xs := by
    have le : excess i k B/unitCost B ≤ gain i xs/unitCost B := by
      rw [h.identity];change X i k B ≤ _;grind
    have := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt h.unit)
    rwa [Rat.div_mul_cancel (by have := h.unit;grind),Rat.div_mul_cancel
      (by have := h.unit;grind)] at this
  unfold start at small
  unfold Boost.settle
  split
  · next pos =>
    rw [if_pos (by unfold excess at pos;grind)] at small
    have xp : 0 < X i k B := (Rat.lt_div_iff h.unit).mpr (by rw [Rat.zero_mul];exact pos)
    exact h.exchange sp sd first second ((switch xp).scale h.unit) small hi
  · next below =>
    have low : excess i k B ≤ 0 := by grind
    split
    · next big =>
      split at small
      · exact h.single sp first low (enough paid) (.inr ⟨small,big⟩)
      · omega
    · next little => exact h.single sd second low (enough payd) (.inl ⟨by omega,hi⟩)

end KMST.Boost
