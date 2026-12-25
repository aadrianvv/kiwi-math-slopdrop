# Wave 1.1 scope: large-width local Ehrhart polynomials

Status: ✅ `KiwiLean.Wave1_1.wave1_1_ranked_closure` proves the complete ranked statement and passes the strict 141-module cold replay with 213 allowed-axiom reports.

## Ranked statement and Lean semantics

The closure packages three independently quantified obligations.

- **Inverse-width rate.** In every finite-dimensional real inner-product space, for every finite nonempty vertex index type, every orthonormal basis and every linear basis whose integer span contains all vertices, and every full-dimensional finite convex hull, the actual `actualLocalEhrhart` coefficients divided by `relativeLatticeVolume` differ coefficientwise from `shiftedEulerian` by at most `W1_1_local_error_constant (d+1) / w`. Here the ambient basis has `d+1` vectors, so the manuscript dimension is `d+1 ≥ 1`. The hypothesis is the explicit lower bound `polytopeCountConstant (d+1) (d+1) ≤ w` together with the literal integer-dual width witness property; thus the ranked existence of a dimension-only threshold is proved with an explicit constant.
- **Real roots and positivity.** For every such ambient dimension there is a positive width `W`, depending only on that dimension, such that every full-dimensional lattice polytope of width at least `W` has strictly positive displayed local Ehrhart coefficients. Its actual polynomial root multiset has cardinality `d+1`, has no duplicates, contains zero, and has every root at most zero. Nonduplication and membership of zero therefore give one simple zero at zero and `d` distinct negative roots in ambient dimension `d+1`.
- **Sharpness.** For every positive `d` and every integer `m ≥ 2`, the explicit scaled simplex has exact integral width `m`, no larger integral width lower bound, and normalized volume `V = m^d`. Some coefficient satisfies
  ```lean
  1 / (((d : ℝ) + 1) * m) ≤
    |p.coeff j / V - (shiftedEulerian d).coeff j / d.factorial|.
  ```
  This rules out a uniform error rate faster than inverse width.

The rate uses ordinary relative volume and hence compares directly with `shiftedEulerian`; the sharpness formula uses the factorial-normalized volume `V = (ordinaryNumerator A P).eval 1` and correspondingly divides the Eulerian polynomial by `d.factorial`. These are the same normalization up to the stated factorial scaling, not different mathematical claims.

All polytopes are actual finite `convexHull`s, all lattice conditions use the actual integer span of the chosen basis, and all polynomials and root multisets are the actual local constructions. The development proves the required face, subdivision, toric-coefficient, volume, lattice-count, Eulerian-root, and scaled-simplex facts locally; no published theorem is taken as a premise.

## Ranked boundary

This covers every positive dimension and arbitrary full-dimensional lattice polytopes, not only simplices. It does not claim an effective numerical value for the root threshold beyond the explicit formal constant, a uniform constant independent of dimension, or classification of all sharpness extremizers.

## Verification

From `formalization/` run:

```bash
./replays/check-wave1-1-cold.sh
```

The replay checks all 141 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires axiom reports for the rate, root, sharpness, and packaged closure theorems. All 213 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms.
