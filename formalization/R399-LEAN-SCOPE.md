# R399: translinearity implies bounded merge-width

Partial formalization of [the ranked result](../results/graphs-and-algorithms/r399-translinear-merge-width/PROOF.md). The target is the implication from translinearity to bounded merge-width, not all four directions in the manuscript.

- [Binary traces and probes](KiwiLean/R399/Traces.lean) provide the shared definitions. [Finite probes](KiwiLean/R399/Probes.lean) construct a bounded probe using the linear trace bound.
- [Suffix density](KiwiLean/R399/SuffixDensity.lean) checks the finite separator counting argument without importing a graph degeneracy theorem. [Online separation](KiwiLean/R399/OnlineSeparation.lean) proves the budget for ordered separated events and their probes from the stated static-clustering certificate.
- [Higher-type discrepancy](KiwiLean/R399/Damping.lean) counts the labels hit by a row disagreement and checks its triangle inequality. [Open-type prediction](KiwiLean/R399/OpenTypePrediction.lean) checks first-type refinement and shows that a selected source row gives a consistent directed prediction on the new parts, with the stated damped discrepancy bound.
- [Symmetric prediction](KiwiLean/R399/SymmetricPrediction.lean) checks the majority rule and its half-pair charge. [The finite charge lemma](KiwiLean/R399/MajorityCharge.lean) sums that charge, and [the row adjustment](KiwiLean/R399/RowBudget.lean) gives the resulting 3M discrepancy budget. [The radius bound](KiwiLean/R399/PredictedBallWidth.lean) proves the growth factor `(3M+1)^r` under the explicit attachment and mismatch assumptions.

The static-clustering supplier, the simultaneous predamping sequence, and the final inference of merge-width from partition width are not proved here. No full ranked badge is assigned.

```sh
lake build +KiwiLean.R399.OnlineSeparation:olean +KiwiLean.R399.OpenTypePrediction:olean +KiwiLean.R399.PredictedBallWidth:olean
```
