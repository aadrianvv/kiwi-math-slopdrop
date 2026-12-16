# R199: sharp finite density and stability for equal subset products

The Lean theorem [`KiwiLean.R199.erdos786`](KiwiLean/R199/Erdos786.lean) checks the full ranked statement of [R199](../results/number-theory-and-additive/r199-erdos-786-finite-product-density/PROOF.md).

- The underlying interval is the positive integers from 1 to N. Each subset is a set of distinct factors, and both empty subsets and overlapping pairs are allowed. The empty product is 1.
- The Hall–Montgomery example uses the strict cutoff $p>N^{1/(1+\sqrt e)}$ and counts prime factors with multiplicity. Lean proves it satisfies the equal-length condition.
- The example's density and the two extremal densities all converge to the same exact constant α, including the weaker equal-parity problem.
- The uniform stability statement quantifies over every sufficiently large N and every equal-parity set with density at least α − δ; its symmetric difference with the comparison set has size at most εN. No exact finite-N bound at α, finite uniqueness, or infinite-set conclusion is asserted.

The proof formalizes the reduction from the subset-product condition to multiplicative signs and proves the real-sign estimates directly. It does not take the Granville–Soundararajan spectrum or stability as an input. Tao's lower example and the original Hall–Montgomery constant are credited in the [manuscript](../results/number-theory-and-additive/r199-erdos-786-finite-product-density/PROOF.md).

## Replay

From `formalization/`, with its pinned Lean and Mathlib:

```sh
lake build +KiwiLean.R199.Erdos786:olean
lake env lean -DwarningAsError=true --error=hasSorry KiwiLean/R199/Erdos786.lean
lake env lean --stdin <<'LEAN'
import KiwiLean.R199.Erdos786
#check KiwiLean.R199.erdos786
#print axioms KiwiLean.R199.erdos786
LEAN
```

The theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.
