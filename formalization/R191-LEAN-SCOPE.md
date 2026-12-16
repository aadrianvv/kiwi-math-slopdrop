# R191: Lean checkpoint

The [incident-moment theorem](KiwiLean/R191/IncidentMoments.lean) checks
the passage to both bounds in [equation (6)](../results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md#2-the-common-cap-operator).
It uses the actual integrated degree of a measurable, bounded kernel
supported on the wet set in both coordinates, and derives its two moment
bounds with constants A² and A from the supplied bilinear estimate A.

This checks the operator-to-moments step only. It does not supply the
common-cap operator estimate, the random-polytope variance comparison,
or the full ranked claim.

From `formalization/`, with the pinned toolchain:

```sh
lake build +KiwiLean.R191.IncidentMoments:olean
```

Separate checked proof components:

- [Half-plane transfer and Plancherel](KiwiLean/R191/R191Fourier.lean):
  the damped half-plane estimate and the bridge from the classical
  Fourier integral to its L² norm. The actual compact-support weighted
  Laplace bound still needs its transform-specific assembly.
- [Tonelli factorization](KiwiLean/R191/GramTonelli.lean) and
  [nonnegative kernel domination](KiwiLean/R191/KernelDomination.lean):
  the Gram factorization and transfer of the majorant estimate to the
  real bilinear bound, with possibly infinite majorant values. These do
  not supply the polar comparison or the transform estimate.
- [Efron–Stein by deletion](KiwiLean/R191/EfronStein.lean):
  variance for actual finite iid draws and a measurable, separately
  bounded statistic of their sample set. Application to random
  polytopes still requires the hull-statistic hypotheses and the
  geometric gain estimates.
