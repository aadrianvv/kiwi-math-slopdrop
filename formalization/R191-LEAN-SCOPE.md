# R191: wet-part variance formalization

This is a partial formalization of the [wet-part variance manuscript](../results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md).

- [Weighted Laplace estimate](KiwiLean/R191/LaplaceSupport.lean) checks
  (3) for the actual support function of a compact set in positive
  dimension, including the literal Fourier normalization.
- [Geometric kernel comparison](KiwiLean/R191/CommonCapKernel.lean),
  [Gram bound](KiwiLean/R191/LaplaceGram.lean) and
  [cap incidence moments](KiwiLean/R191/CapIncidence.lean) check (4)–(6).
  The final two bounds use the real volumes of the actual wet set and
  cap-partner sets. They do not assume the bilinear operator bound or
  a postulated cap relation. The extended-real kernel may be infinite
  at exceptional boundary points.
- [Tuple bound](KiwiLean/R191/TupleBarycenter.lean) verifies (7) by a
  measurable barycenter envelope, and [cap measurability](KiwiLean/R191/CapMeasurability.lean)
  checks measurable common-cap relations.
- [Efron–Stein](KiwiLean/R191/EfronStein.lean),
  [overlap moments](KiwiLean/R191/OverlapMoment.lean) and
  [dyadic variance](KiwiLean/R191/DyadicVariance.lean) give the iid
  variance reduction and shell summation. The abstract overlap
  theorem takes explicit geometric witness data, and the dyadic
  theorem takes the shell estimates and wet-part scale comparison.

The full variance comparison for both statistics on actual binomial and Poisson
hulls is not yet asserted. Replay the central checked endpoints from
`formalization/`, with its existing pinned dependencies:

```sh
lake build +KiwiLean.R191.CapIncidence:olean +KiwiLean.R191.TupleBarycenter:olean \
  +KiwiLean.R191.DyadicVariance:olean +KiwiLean.R191.OverlapMoment:olean
```

## Actual binomial upper bounds

[The wet comparison](KiwiLean/R191/WetComparison.lean) is obtained from
the common-cap bilinear estimate and exact-volume nested subcaps; it is
not an extra axiom or hypothesis. Together with the geometric volume
and face gain estimates, this gives [both binomial upper bounds](KiwiLean/R191/BinomialUpper.lean):
for every dimension at least two, compact convex unit-volume K, and
sample size at least 4d+1, the volume variance is at most a
dimension-only constant times w(1/n)/n and every face-count variance
has the corresponding dimension-only upper bound times n w(1/n).

The lower estimates are not part of these endpoints. No full ranked badge is assigned. Replay with
`lake build +KiwiLean.R191.BinomialUpper:olean`.


## Actual Poisson upper bounds

[The Poisson endpoints](KiwiLean/R191/PoissonUpper.lean) check the same
two dimension-uniform upper orders for an actual Poisson number of iid
sample points. They cover every real intensity at least 32d, each face
coordinate and ambient volume, for compact convex unit-volume K in
dimension at least two. The proof uses the Poisson law and Poincaré
inequality, the wet comparison, and the same checked shell-gain
bounds. The matching volume lower bounds are given below.

Replay with `lake build +KiwiLean.R191.PoissonUpper:olean`.

## Actual volume lower bounds

[Both volume lower bounds](KiwiLean/R191/ActualVolumeLower.lean) check
the matching wet-part order for the actual binomial and Poisson hull
volumes. The positive constants and eventual thresholds depend only on
dimension, not on the compact convex unit-volume body. The argument
constructs positive-volume patches for wet points using symmetric cores,
bounds the expected insertion gain by hit-and-avoidance events, and
takes a first-order variance projection. Conditioning on the Poisson
sample count gives the real-intensity bound. There are no assumed
variance or cap-packing inequalities in the final statements.

The face-count lower bounds remain open in Lean, so the complete
ranked entry is still partial. Replay with
`lake build +KiwiLean.R191.ActualVolumeLower:olean`.
