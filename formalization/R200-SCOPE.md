# R200 formalization scope

Status: 🟡 verified IID upper bound on the prime-field alphabet and under fixed-subset restriction, not a closure of the complete ranked row.

## Checked statements

The development reuses `KiwiLean.R209.commonOrderLength`, the largest subset on which two orders agree. For the injective lexicographic keys used here, this is the usual longest-common-subsequence length. `uniformAvg` is expectation under the uniform law on a nonempty finite type; product-type lemmas prove independence and Fubini for these finite averages.

`KiwiLean/R200/OrderMean.lean` proves the uniform-order tail bound from the exact forbidden-permutation count and establishes

```text
uniformOrderMean_le : uniformOrderMean reference ≤ 8 * √p
```

for every `p` and every reference order. The proof uses a layer-cake sum, the threshold `⌈4√p⌉`, the existing exponential tail estimate, and a checked geometric-series bound. The constant 8 is intentionally weaker than the manuscript’s 7 because R200 claims only an absolute constant.

`FieldMean.lean` transfers this bound to every reference in `ZMod p ≃ Fin p`. `Draw.lean` defines a draw as an independent uniform index, primary order, and shared innermost order. It reuses the exact R209 same-index product formula and distinct-index `<4p` bound, then proves:

- `uniformDrawLCS_le`: for every fixed first draw, the average over the second independent draw is at most `68p`.
- `uniformDrawPairLCS_le`: the average over two independent uniform draws is at most `68p`.
- `uniformRestrictedDrawLCS_le`: for every embedding `e : Fin n ↪ Letter (ZMod p)`, restricting both keys along `e` still has IID average at most `68p`.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-r200.sh
```

The script checks all source hashes, recompiles every reused R209 dependency and all four R200 modules from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints the main axiom reports.

## Outstanding ranked scope

The restricted pushforward law has not yet been packaged as an explicit probability law on `S_n`, and no prime has yet been selected for arbitrary `n`. The final real-valued `C*n^(1/3)` estimate, the infimum over all laws, the three-permutation inequality `n ≤ L₁₂L₁₃L₂₃`, and the lower bound `n^(1/3) ≤ F(n)` remain unformalized. Thus the checked upper-bound infrastructure is not marked as a full ranked closure.
