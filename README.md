# kmst-formalization

Lean proofs for *A 1.94281-Approximation for k-MST*.

Run `lake build` in this directory with Lean 4.30.0. The project uses Lean's
standard library and includes the adapted [WordRAM model](WordRAM/Model.lean)
under its [Apache 2.0 license](LICENSE-WordRam). The default target
[Proof.lean](Proof.lean) imports both algorithms and prints the axioms of the
main results.

## Reading the statements

Start with [the graph definitions](KMST/Graph.lean) and
[`KMST.RAM.Short.Claim`](KMSTRAM/IntegerCosts/Wire.lean). For a connected
undirected graph with nonnegative rational edge costs and $1 \le k \le n$,
`Feasible` requires a tree on exactly $k$ vertices using input edges.
`Claim` compares its cost with every feasible tree. It also proves that
one deterministic word-RAM program computes the specified output in
polynomial time in the binary input length, using logarithmic word size.
Numerators and denominators are encoded as sequences of binary digits.

| Paper | Lean declaration |
| --- | --- |
| Theorem 1, factor 1.94281 | [`KMST.RAM.Short.main194281`](KMSTRAM/IntegerCosts/Main.lean) |
| Theorem 1, every fixed $\delta > 0$ | [`KMST.RAM.Short.main_delta`](KMSTRAM/IntegerCosts/Main.lean) |
| Theorem 2, rooted prize inequality used by the algorithm | [`KMST.PrizeFlow.rooted_comparison`](KMST/PrizeFlow/Rooted.lean) |
| Theorem 3, conditional one-purchase reduction | [`KMST.RAM.Short.reduction`](KMSTRAM/IntegerCosts/Main.lean) and [`KMST.IntegerCosts.calls`](KMST/IntegerCosts/OnePurchase.lean) |
| Appendix B, factor 1.93135 | [`KMST.RAM.Short.main193135`](KMSTRAM/Boost/Short.lean) |

Theorem 1 uses the [minimum bottleneck](KMST/IntegerCosts/Bottleneck.lean),
[integer rounding](KMST/IntegerCosts/Rounding.lean) and
[integer guesses](KMST/IntegerCosts/Grid.lean). The proof computes the
bottleneck by growing a tree from each start vertex and minimizing the
largest edge. The paper finds the same threshold by sorting edges.
The [cost bound](KMST/IntegerCosts/OnePurchase.lean) reserves $14\eta$
for the rounded instance and at most $6\eta$ for the transfer back to
original costs. Appendix B uses [geometric guesses](KMST/Boost/Prices.lean)
on the original rational costs.

## Scope of the intermediate results

Theorem 2 is specialized to complete connected graphs and the prize
vectors induced by the growth procedure. The comparison holds against
every rooted competitor. Theorem 3 uses the [parameter family](KMST/Parameters.lean)
in which $\xi = \eta$ is a reciprocal integer and $\kappa$ is derived
from $\alpha$ and $\xi$. The conditional proof takes the prize inequality
and a time bound for the requests made by the algorithm. These specializations
suffice for the two approximation results above. Both headline results
include the solver proofs and have no oracle hypothesis.
