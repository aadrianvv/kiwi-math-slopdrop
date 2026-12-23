# R200 formalization scope

Status: 🟡 verified two-sided bound for an explicit IID permutation law when `n = p³`, not yet a closure for every `n` or for the infimum over all laws.

## Checked statements

The development reuses `KiwiLean.R209.commonOrderLength`, the largest subset on which two orders agree. For the injective lexicographic keys used here, this is the usual longest-common-subsequence length. `uniformAvg` is expectation under the uniform law on a nonempty finite type; product-type lemmas prove independence and Fubini for these finite averages.

`KiwiLean/R200/OrderMean.lean` proves the uniform-order tail bound from the exact forbidden-permutation count and establishes `uniformOrderMean_le : uniformOrderMean reference ≤ 8 * √p` for every `p` and reference order. The proof uses a layer-cake sum, the threshold `⌈4√p⌉`, the existing exponential tail estimate, and a checked geometric-series bound. The constant 8 is intentionally weaker than the manuscript’s 7 because R200 claims only an absolute constant.

`FieldMean.lean` transfers this bound to every reference in `ZMod p ≃ Fin p`. `Draw.lean` defines a draw as an independent uniform index, primary order, and shared innermost order. It reuses the exact R209 same-index product formula and distinct-index `<4p` bound, then proves `uniformDrawLCS_le ≤ 68p`, `uniformDrawPairLCS_le ≤ 68p`, and the same upper bound under every fixed-subset embedding.

### Lower bound for every finite law

`Ending.lean` defines agreeing subsets ending at a letter and proves that the ending LCS is at least one, at most the full LCS, and strictly increases when both orders move from `a` to `b`. `LowerBound.lean` uses orientation pigeonhole to prove that the three ending lengths are injective and derives the exact inequality

```text
card_le_commonOrderLength_product : p ≤ L₁₂ * L₁₃ * L₂₃.
```

`Probability.lean` defines an arbitrary finite law by nonnegative weights summing to one, with explicit pair and triple IID expectations. Weighted AM–GM and the three marginal identities prove `cubeRoot_card_le_pairExpectation`: for **every** finite law on `S_p`, its pair expectation is at least `p^(1/3)`.

### Actual permutation law for `n = p³`

`Rank.lean` constructs an order-preserving rank with `Finset.orderIsoOfFin` and turns any injective key into a genuine permutation equivalence on `Fin (card α)`, preserving `commonOrderLength` exactly. `Pushforward.lean` defines map and product laws and proves expectation and pair-expectation preservation.

`PermutationLaw.lean` pushes the uniform draw law through this permutation construction. `pairExpectation_drawLaw_bounds` proves, for the actual resulting law on `S_n` with `n = p³`,

```text
n^(1/3) ≤ E[LCS] ∧ E[LCS] ≤ 68 * n^(1/3).
```

## Reproducible verification

From `formalization` run:

```bash
./replays/check-r200.sh
```

The script checks all source hashes, recompiles every reused R209 dependency and all ten R200 modules from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints the main axiom reports.

## Outstanding ranked scope

Arbitrary `n` still requires selecting a suitable prime, restricting to a fixed `n`-letter subset, and packaging that restricted pushforward as a law on `S_n` with the real `C*n^(1/3)` estimate. The ranked infimum `F(n)` over all probability laws has not yet been defined and bounded; the separate `n = 1` convention also remains. Thus the explicit prime-cube law and the general finite-law lower bound are verified, but the complete ranked statement is not yet marked closed.
