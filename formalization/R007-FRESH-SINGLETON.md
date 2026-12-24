# A fresh singleton removes the early-end boundary problem

**Scope.** This is an optional modification of the coupling in §3 of `equivalent.md`. It proves continuity of the left decision boundary in §5 under reference conditioning, without any assertion about the law of a prefix given the entire infinite suffix. It does not replace the endpoint renewal or exact-size local limit theorem.

For each required ordered difference, sample the positive wing's first exponential `E₁` from fresh auxiliary randomness independent of all reference Gaussian sheets, the negative wing, and the other exponential or geometric counts. Put `X₁ = floor(M E₁)` as usual. The Gaussian cell on the dyadic singleton `[1,2)` is drawn separately; no other block changes. For every fixed p its contribution to the partial-sum coupling cost on this one block is O_p(1), from the bounded moments of a centered exponential, its rounded version, and a standard normal increment. The reference survival event can bias the local Gaussian cell, but the existing local moment bound (5) covers it; the fresh exponential is not biased at all. In the normalized k-th comparison the discrepancy is O_p(k^{-1/2}) and its macroscopic path contribution is O_p(M^{-1/2}). Both are within (6) and (7).

This modification works **simultaneously for all k**, since min(1,k/1)=1 for every positive integer k. For a finite nonempty family of left cuts, multiply each inequality by its positive normalization 2√k. Once all data other than E₁ are fixed they become E₁≥H_k. Thus the probability of passing **all** the comparisons, conditional on those data, is exactly

```
exp(-max(0,max_k H_k)).
```

The weight is 1-Lipschitz in the maximum threshold and lies in (0,1] whenever the finite deficits are finite. The probability of equality at any specified threshold is zero. No independence of the deficits themselves, common slope for normalized outputs, or absolute continuity of a conditioned Gaussian suffix is required. The maximum is 1-Lipschitz for the sup norm on the whole deficit vector, so the estimate does not grow with the number of early cuts. For two ordered tests, use a distinct fresh exponential in each of the two disjoint positive wings; the conditional weights multiply.

The law of the remaining environment may **already** be its conditioned law under A(D), since A(D) uses only Gaussian sheets. For the later exact-size limit, a bounded density relative to this product law continues to assign every equality event mass zero; the exact product integration formula itself is not asserted unchanged under a weight that depends on the reserved E₁. Working first at finite cutoff on the left and then taking the exponentially or summably controlled tails is sufficient for the manuscript's compact-end step.

Lean target: `KiwiLean.R007.FreshSeed.reserved_cuts_integral` for arbitrary finite families and arbitrary measurable environment laws; `seed_boundary_null` for random thresholds. The document is mathematical evidence, not by itself a native replay receipt.
