# A 1.94281-Approximation for $k$-MST

Lean 4 proofs of the approximation guarantees and deterministic polynomial
running times in the paper. [`KMST.RAM.Short.Claim`](KMSTRAM/IntegerCosts/Wire.lean)
states the cost and time bounds for a program that returns a tree on exactly
$k$ vertices using logarithmic-size words.

| Result | Lean declaration |
| --- | --- |
| Theorem 1, factor 1.94281 | [`KMST.RAM.Short.main194281`](KMSTRAM/IntegerCosts/Main.lean) |
| Theorem 1, factor $1 + 2\sqrt{2}/3 + \delta$ for every fixed $\delta > 0$ | [`KMST.RAM.Short.main_delta`](KMSTRAM/IntegerCosts/Main.lean) |
| Appendix B, factor 1.93135 | [`KMST.RAM.Short.main193135`](KMSTRAM/Boost/Short.lean) |

## Build

Run `lake build` with Lean 4.30.0. The entry point [Proof.lean](Proof.lean)
imports both algorithms and prints the axioms used by the main proofs.

## Acknowledgment

Our [word-RAM model](WordRAM/Model.lean) is adapted from Mahdi Jafari's
[WordRAM](https://github.com/mahdi-jfri/WordRam) at
[commit `9807ba8`](https://github.com/mahdi-jfri/WordRam/commit/9807ba8397a431c7896e2528fe1852879f864113)
under the [Apache 2.0 license](LICENSE-WordRam).
