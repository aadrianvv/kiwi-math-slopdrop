# Wave 42.6 scope: sharp worst-case random-permutation compression

Status: ✅ `KiwiLean.Wave42_6.wave42_6_ranked_closure` proves the complete ranked statement and passes the strict 29-module cold replay with 41 allowed-axiom reports.

## Ranked statement and Lean semantics

For a finite coordinate type `α`, `matrixAdmissible A` requires `Aᵀ * A = 1` and zero sum in every column. `matrixMean A` is the exact finite uniform permutation average of the mathlib L2 operator norm of `Aᵀ * (permutationMatrix σ * A)`, and `matrixWorst α p` is the literal `sSup` over all admissible matrices. Thus the formalization uses the ranked matrix product and expectation, not an abstract norm proxy.

For every `2 ≤ Fintype.card α`, `0 < p`, and `p ≤ Fintype.card α - 1`, the closure proves

```text
(1/4096) * min 1 (p / √|α|) ≤ matrixWorst α p
matrixWorst α p ≤ 2 * min 1 (p / √|α|).
```

These absolute-constant bounds are the ranked sharp order `min(1,p/√d)`; the source explicitly disclaims an exact finite-dimensional optimizer classification. The closure also proves:

- for every real `C`, some admissible `d,p` satisfy `C * √(p/d) < matrixWorst (Fin d) p`, refuting the proposed uniform square-root-ratio bound;
- for every sequences `d,p` with `2 ≤ d n`, `p n ≤ d n - 1`, and `p n / √(d n) → ∞`, the matrix worst means tend to `1`;
- `matrixWorst α p = worstMean α p`, identifying the matrix supremum with the orthonormal-subspace formulation.

The deterministic high-rank norm-one theorem `compression_norm_of_high_rank` and the exact matrix-product/norm identities are also rebuilt and axiom-audited as companions.

## Ranked boundary

No exact optimizer classification, incoherence assumption, external operator-norm theorem, or finite computation is assumed. The sparse balanced-block lower bound, Frobenius upper bound, overlap estimates, and limit argument are proved in the local modules. The separate Python replay is sanity-only.

## Verification

From `formalization/` run:

```bash
./replays/check-wave42-6.sh
```

The replay checks source hashes and rebuilds all 29 local modules from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 41 reports use only `propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `native_decide`, and custom axioms are rejected. The pinned mathlib oleans are used as the external package cache; every local project module is rebuilt.
