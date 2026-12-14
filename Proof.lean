import KMSTRAM.IntegerCosts.Main
import KMSTRAM.Boost.Short
import KMST.PrizeFlow.Rooted

/-!
# A 1.94281-Approximation for k-MST

The assertions below check the dependencies of the public results during
the default Lake build. See KMST.RAM.Short.Claim for the input, output,
cost comparison and time bound of the same deterministic program.
-/

-- Theorem 1, including the fixed-accuracy family.
#print axioms KMST.RAM.Short.main194281
#print axioms KMST.RAM.Short.main_delta
#print axioms KMST.RAM.Short.standard194281

-- Sections 6 and 7, for the prize instances arising in the reduction.
#print axioms KMST.PrizeFlow.rooted_comparison
#print axioms KMST.IntegerCosts.calls
#print axioms KMST.RAM.Short.reduction
#print axioms KMST.RAM.Short.one_purchase

-- Appendix B, including the polynomial-time Steiner routine.
#print axioms KMST.Steiner.solver_spec
#print axioms KMST.RAM.Short.main193135
#print axioms KMST.RAM.Short.standard193135
