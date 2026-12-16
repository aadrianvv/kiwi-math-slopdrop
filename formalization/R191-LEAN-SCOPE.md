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

The end-to-end variance comparison for actual binomial and Poisson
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
bounds. No lower variance bound is claimed.

Replay with `lake build +KiwiLean.R191.PoissonUpper:olean`.
