# Wave 2.5 scope: normalized curvature–diameter counterexamples

Status: ✅ `KiwiLean.Wave2_5Local.wave2_5_ranked_closure` proves the complete ranked statement and passes the strict five-module cold replay with 33 allowed-axiom reports.

## Ranked statement and Lean semantics

The ranked row asks whether the proposed normalized graph-curvature/diameter relation holds for all regular graphs. It is refuted by an infinite family of clique blowups of hypercubes with exact curvature certificates.

For every `k ≥ 5` and `m ≥ 2`, `wave2_5_ranked_closure` uses the actual finite `SimpleGraph (Vertex k m)` named `graph k m` and proves:

```text
(graph k m).Connected
(graph k m).IsRegularOfDegree ((k+1)*m-1)
(graph k m).diam = k
1 / ((k+1)*m-1 : ℝ) + 1 / (graph k m).diam < ⨅ p, curvature ((k+1)*m-1) p.
```

Thus every member is connected, has exact degree `(k+1)m-1` and diameter `k`, and strictly violates the conjectured upper bound. The vertex type is finite, so the indexed infimum is the minimum over the actual vertices.

`curvature d p` is the `sSup` of all real `c` satisfying `c * GammaNorm ... ≤ Gamma2Norm ...` for every real test function. `GammaNorm` and `Gamma2Norm` are the carré-du-champ operators of the normalized Laplacian `L/d`; this is the normalized Bakry–Émery curvature in the ranked statement, not an unnormalized or Ollivier substitute. The proof supplies both the uniform lower certificate and the boundedness needed to evaluate the supremum.

## Construction and premises

`Wave2_5CubeGraph.lean` defines the clique blowup and proves regularity, connectedness, exact diameter, adjacency, and distance-two neighborhoods. `Wave2_5Gamma.lean` proves the normalized operator identities and second-sphere elimination. `Wave2_5Blocks.lean` and `Wave2_5Local.lean` prove the exact moment estimates and uniform strict margin for every vertex and every real test function. All premises are local Lean theorems; no external curvature certificate or computation is used.

## Ranked boundary

The separate exact radical curvature value at the 64-vertex instance `k=5, m=2`, the supporting diameter-two and amply-regular results, and the necessary constant in a possible replacement inequality are outside this ranked row and are not claimed by the closure alias.

## Verification

From `formalization/` run:

```bash
./replays/check-wave2-5.sh
```

The replay checks source hashes and rebuilds five local modules sequentially from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires the graph, operator, moment, uniform-family, and final-closure axiom reports; rejects `sorry`, `admit`, `native_decide`, and custom axioms; and confirms that all 33 reports use only `propext`, `Classical.choice`, and `Quot.sound`. No ranked obligation remains.
