import KMST.Bit.Windows

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.Bit
open Support

variable {α β : Type} {xs : List (Weight α)} {next : α → List (Weight β)}
  {n m k d t l : Nat} {vs : List Nat} {acct : β → Nat → Rat}

def branchBits (m l : Nat) := l * (2*(m+1))
def updateBits (m k l v : Nat) := branchBits m l + slideBits k l v * l

theorem branch_bits (old : Masses n xs) (len : (branch next xs).length ≤ l)
    (small : ∀ x ∈ xs, ∀ y ∈ next x.item, Small m y.mass) :
    Masses (n + branchBits m l) (branch next xs) := by
  let qs := xs.flatMap fun x => (next x.item).map Weight.mass
  have eq : qs.length = (branch next xs).length := by
    suffices ∀ ys : List (Weight α),
        (ys.flatMap fun x => (next x.item).map Weight.mass).length = (branch next ys).length from
      this _
    intro ys
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      unfold branch at *
      simp only [List.flatMap_cons,List.length_append,List.length_map,ih]
  have room : Param.digits qs ≤ branchBits m l := by
    apply Nat.le_trans (data_size (n := m) ?_)
    · exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_eq eq) len)
    intro q hq
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hq
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    exact small _ hx _ hy
  obtain ⟨b,pos,le,all⟩ := old
  obtain ⟨pq,bq,each⟩ := Param.common_size qs
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) room
  refine ⟨_,Nat.mul_pos pos pq,?_,?_⟩
  · rw [Nat.pow_add];exact Nat.mul_le_mul le (Nat.le_trans bq bound)
  intro z hz
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  exact (all _ hx).mul ((each _ (List.mem_flatMap.mpr
    ⟨_,hx,List.mem_map.mpr ⟨_,hy,rfl⟩⟩)).mono bound)

theorem row_fit (pos : 0 < d) (le : d ≤ 2^k) (vs : List Nat)
    (ok : ∀ x ∈ xs, ∀ y ∈ next x.item, ∀ v, On d k (acct y.item v)) :
    CoordinatesFit k (coordinates vs acct) (branch next xs) := by
  refine ⟨d,pos,le,?_⟩
  intro f hf a ha
  rcases List.mem_cons.mp hf with rfl|tail
  · exact ⟨d,by rw [Rat.intCast_natCast,Rat.one_mul],by simpa using le⟩
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp tail
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  exact ok _ hx _ hy v

theorem update_bits (old : Masses n xs) (len : (branch next xs).length ≤ l)
    (small : ∀ x ∈ xs, ∀ y ∈ next x.item, Small m y.mass)
    (law : Law xs) (laws : ∀ x ∈ xs, Law (next x.item))
    (pos : 0 < d) (le : d ≤ 2^k) (vs : List Nat)
    (ok : ∀ x ∈ xs, ∀ y ∈ next x.item, ∀ v, On d k (acct y.item v)) :
    Masses (n + updateBits m k l (vs.length+1)) (update vs acct next xs) := by
  have initial := branch_bits old len small
  have large := Nat.le_trans len (Nat.le_of_lt (Nat.lt_two_pow_self (n := l)))
  have h := loop_bits initial (row_fit pos le vs ok) (branch_law law laws).1 large
    (branch next xs).length
  simp only [coordinates,List.length_cons,List.length_map] at h
  rw [updateBits,← Nat.add_assoc]
  exact h.mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ len) _)

theorem slide_mono {a b : Nat} (le : a ≤ b) (k l : Nat) : slideBits k l a ≤ slideBits k l b := by
  have x := Nat.mul_le_mul_left (k+l) le
  have y : stepBits ((k+l)*a) k l ≤ stepBits ((k+l)*b) k l := by unfold stepBits;omega
  have z := Nat.mul_le_mul y le
  unfold slideBits directionBits;omega

theorem update_mono {a b : Nat} (le : a ≤ b) (m k l : Nat) :
    updateBits m k l a ≤ updateBits m k l b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (slide_mono le k l)) _

end KMST.Bit
