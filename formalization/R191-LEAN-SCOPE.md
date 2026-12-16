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
