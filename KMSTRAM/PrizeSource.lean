import KMSTRAM.PrizeOutput

/-! Polynomial bit bounds for a prize call on any of the retained metrics.
Both the integer grid and the two-tree search use this interface. -/
namespace KMST.RAM
open Growth Param PrizeFlow
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [knobs : Tuning]
variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {i : ι → Input}

structure PremiumJob (src : ι → List Nat) (x : ι → Data) (i : ι → Input)  : Prop extends Problem src x i where
  valid : ∀ j, (i j).fixed ⊆ (i j).vertices
  conn : ∀ j, Connected (i j).G
  full : ∀ j, Purchase.Complete (i j).G

theorem priceRoom (N : Nat) : N ≤ Bit.priceBits N := by
  have large (n x : Nat) (p : 0 < n) : x ≤ n*x := by
    simpa using Nat.mul_le_mul_right x (show 1 ≤ n from p)
  have a := large resolution N (Nat.lt_of_lt_of_le (by decide) resolution_ge)
  have b := large Bit.priceStepBits (resolution*N) (by
    unfold Bit.priceStepBits Bit.storage
    have := (1+explicit.eta).den_pos
    omega)
  unfold Bit.priceBits Bit.guessBits
  omega

theorem PremiumJob.source (h : PremiumJob src x i) : ∃ N, PrizeInput src i N := by
  obtain ⟨d,cap,edges⟩ := h.graphRun.size.prices
  let N j := (i j).G.n + (i j).G.edges.length + d j +
    width (i j).price.num.natAbs + width (i j).price.den
  refine ⟨N,((((h.order.add h.graphRun.size.edges).add cap).add
    h.price.size.num).add h.price.size.den),?_,?_,fun j => ⟨KMST.Test.metric_tests,h.conn j,h.full j⟩⟩
  · intro j
    refine ⟨by unfold N;omega,?_,?_⟩
    · exact Nat.le_trans (show (i j).G.edges.length ≤ N j by unfold N;omega)
        (by rw [Nat.pow_two];exact Nat.le_mul_self _)
    · intro e he
      apply (edges j e (List.mem_append_left _ he)).mono
      unfold Bit.metricBits
      rw [Nat.add_mul,Nat.one_mul]
      have : d j ≤ N j := by unfold N;omega
      omega
  · intro j
    have enough := priceRoom (N j)
    constructor
    · exact Nat.le_trans (Nat.le_of_lt (width_lt _))
        (Nat.pow_le_pow_right (by decide) (by unfold N at *;omega))
    · exact Nat.le_trans (Nat.le_of_lt (width_lt _))
        (Nat.pow_le_pow_right (by decide) (by unfold N at *;omega))

end KMST.RAM
