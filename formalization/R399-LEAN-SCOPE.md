# R399: translinearity implies bounded merge-width

Lean formalization of [the ranked result](../results/graphs-and-algorithms/r399-translinear-merge-width/PROOF.md). The target is the implication from translinearity to bounded merge-width, not all four directions in the manuscript.

- [Binary traces and probes](KiwiLean/R399/Traces.lean) provide the shared definitions. [Finite probes](KiwiLean/R399/Probes.lean) construct a bounded probe using the linear trace bound.
- [Suffix density](KiwiLean/R399/SuffixDensity.lean) checks the finite separator counting argument without importing a graph degeneracy theorem. [Online separation](KiwiLean/R399/OnlineSeparation.lean) proves the budget for ordered separated events and their probes from the stated static-clustering certificate.
- [Higher-type discrepancy](KiwiLean/R399/Damping.lean) counts the labels hit by a row disagreement and checks its triangle inequality. [Open-type prediction](KiwiLean/R399/OpenTypePrediction.lean) checks first-type refinement and shows that a selected source row gives a consistent directed prediction on the new parts, with the stated damped discrepancy bound.
- [Symmetric prediction](KiwiLean/R399/SymmetricPrediction.lean) checks the majority rule and its half-pair charge. [The finite charge lemma](KiwiLean/R399/MajorityCharge.lean) sums that charge, and [the row adjustment](KiwiLean/R399/RowBudget.lean) gives the resulting 3M discrepancy budget. [The radius bound](KiwiLean/R399/HigherTypeBall.lean) proves the growth factor `(3M+1)^r` under the explicit attachment and mismatch assumptions.

These modules are combined by the final theorem below.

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

The full ranked implication is checked without supplied clustering or conversion theorems.

```sh
lake build +KiwiLean.R399.Simultaneous:olean +KiwiLean.R399.UniformProjection:olean +KiwiLean.R399.HigherTypeBall:olean +KiwiLean.R399.DirectedTypePrediction:olean +KiwiLean.R399.FlipBallRefinement:olean
```

## The full ranked implication

[The fixed first-order transduction language](KiwiLean/R399/Translinear.lean)
uses a finite list of arbitrarily interpreted unary marks, symmetrized
binary formulas with loops deleted, and arbitrary induced outputs
up to a vertex embedding. The linear trace constant can vary by formula.
[Higher-type growth](KiwiLean/R399/HigherGrowth.lean) encodes the higher
types using marked proxy columns, and obtains their linear bound from
the translinearity hypothesis. No external higher-type theorem is used.

[Symmetric majority adjustment](KiwiLean/R399/RepresentativeMajority.lean)
uses one representative from each fine block. The
[damped transition flip](KiwiLean/R399/DampedFlip.lean) turns its
mismatch budget into the actual bounded ball for a single chosen flip.
[The full merge-width conversion](KiwiLean/R399/MergeWidth.lean)
uses nested transversals, the finite transversal flip and monotone
resolved pairs, so the merge-width result measures preceding-part
labels against the next graph of resolved pairs.

[The main theorem](KiwiLean/R399/Main.lean)
`Translinear.bounded_merge_width` proves that every translinear
class of finite simple graphs has bounded merge-width at each fixed
radius, with the bound uniform in the graph. The class need not be
hereditary. It proves the ranked direction (4) ⇒ (1); the previously
known reverse and companion implications, and polynomial running-time
claims, are not part of this Lean statement.

```sh
lake build +KiwiLean.R399.Main:olean
lake env lean --stdin <<'LEAN'
import KiwiLean.R399.Main
#check KiwiLean.R399.Translinear.bounded_merge_width
#print axioms KiwiLean.R399.Translinear.bounded_merge_width
LEAN
```
