# R399: translinearity implies bounded merge-width

Partial formalization of [the ranked result](../results/graphs-and-algorithms/r399-translinear-merge-width/PROOF.md). The target is the implication from translinearity to bounded merge-width, not all four directions in the manuscript.

- [Binary traces and probes](KiwiLean/R399/Traces.lean) provide the shared definitions. [Finite probes](KiwiLean/R399/Probes.lean) construct a bounded probe using the linear trace bound.
- [Suffix density](KiwiLean/R399/SuffixDensity.lean) checks the finite separator counting argument without importing a graph degeneracy theorem. [Online separation](KiwiLean/R399/OnlineSeparation.lean) proves the budget for ordered separated events and their probes from the stated static-clustering certificate.
- [Higher-type discrepancy](KiwiLean/R399/Damping.lean) counts the labels hit by a row disagreement and checks its triangle inequality. [Open-type prediction](KiwiLean/R399/OpenTypePrediction.lean) checks first-type refinement and shows that a selected source row gives a consistent directed prediction on the new parts, with the stated damped discrepancy bound.
- [Symmetric prediction](KiwiLean/R399/SymmetricPrediction.lean) checks the majority rule and its half-pair charge. [The finite charge lemma](KiwiLean/R399/MajorityCharge.lean) sums that charge, and [the row adjustment](KiwiLean/R399/RowBudget.lean) gives the resulting 3M discrepancy budget. [The radius bound](KiwiLean/R399/PredictedBallWidth.lean) proves the growth factor `(3M+1)^r` under the explicit attachment and mismatch assumptions.

These modules are intermediate results; no full ranked badge is assigned.

```sh
lake build +KiwiLean.R399.OnlineSeparation:olean +KiwiLean.R399.OpenTypePrediction:olean +KiwiLean.R399.PredictedBallWidth:olean
```

## Static clustering, nested predamping, and the width handoff

[Weighted one-inclusion](KiwiLean/R399/OneInclusion.lean) and
[uniform projection](KiwiLean/R399/UniformProjection.lean) check the
manuscript's finite weighted projection bound. [Error trimming](KiwiLean/R399/TrimErrors.lean)
and [static clusters](KiwiLean/R399/StaticClusters.lean) give the full
static partition from linear trace growth, with explicit constants.
[Simultaneous predamping](KiwiLean/R399/Simultaneous.lean) proves the
nested sequence from linear trace growth and the higher-type refiner
interface. The proof checks the bookkeeping, adaptive probe history,
budget saturation and preservation under propagating updates.

[The actual higher types](KiwiLean/R399/HigherTypes.lean) implement
the complete and anticomplete bits, excluding the vertex itself,
and verify refinement as the base set grows.
[Attachment](KiwiLean/R399/HigherTypeAttachment.lean) and
[the actual ball bound](KiwiLean/R399/HigherTypeBall.lean) derive the
iterated growth estimate from a block prediction with bounded
row discrepancies. [Directed type prediction](KiwiLean/R399/DirectedTypePrediction.lean)
constructs that initial prediction from a damped transition.

[The transversal flip theorem](KiwiLean/R399/TransversalFlip.lean)
checks a residual-path guarantee in every original block flip,
strengthening the distance bound of [Drabik et al., Lemma 5.2](https://arxiv.org/abs/2602.23867)
to three. [Refined width](KiwiLean/R399/FlipBallRefinement.lean)
formalizes the local trace-counting bound for the refinement used
by their conversion. It works both for a single chosen flip and for
the intersection of all flip balls.

A higher-type linear bound from the actual first-order transduction
hypothesis and the exact final merge sequence remain to be assembled.

```sh
lake build +KiwiLean.R399.Simultaneous:olean +KiwiLean.R399.UniformProjection:olean +KiwiLean.R399.HigherTypeBall:olean +KiwiLean.R399.DirectedTypePrediction:olean +KiwiLean.R399.FlipBallRefinement:olean
```
