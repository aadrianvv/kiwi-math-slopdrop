# Wave 5.7 scope: exact quadratic Steiner sparsifiers at bounded treewidth

Status: ✅ `KiwiLean.Wave5_7.wave5_7_ranked_closure` proves the complete ranked bounded-treewidth statement and passes the strict 31-module cold replay with 43 allowed-axiom reports.

## Ranked statement and Lean semantics

The closure packages all ranked obligations:

- For every finite simple unweighted graph with a `TreeBags` decomposition of width `w`, every nonempty terminal set `X`, and every connecting subgraph with at most `L` edges, there is an exact-preserving subgraph with at most
  ```lean
  2*X.card*((w+1).choose 2) + 4*X.card*(2^(2*w+2)*L)
  ```
  edges. `Preserves` requires both inclusion in the original edge set and preservation of every terminal subset's minimum connecting-subgraph cardinality.
- The outer-cycle specialization gives the corresponding bound with `X` the `k` boundary vertices and `L = k−1`, hence the ranked `O(k²)` bound at every fixed width.
- For every positive `d`, the explicit subdivided wheel has a width-three `TreeBags` decomposition and `8*d` rim terminals. Every exact-preserving edge set has at least `(8*d)^2/8` edges.
- The same wheel family has an injective straight-line drawing with no vertex on an open edge and no crossings of distinct open edges; all drawing segments lie in the closed triangle, the rim vertices are exactly its boundary vertices, the rim trace is the whole boundary, and rim adjacency has the stated explicit characterization.

Thus the quadratic lower bound applies to an actual planar width-three family, not only to an abstract graph or a distance-only approximation. The decomposition, local replacement, opposite-pair forcing, drawing, and edge-count arguments are local Lean proofs.

## Ranked boundary

This proves the exact quadratic sparsifier theorem at every bounded treewidth and tightness already at width three. The unrestricted arbitrary-plane-graph question and the separate distance-only illustration are outside the ranked closure.

## Verification

From `formalization/` run:

```bash
./replays/check-wave5-7-cold.sh
```

The replay checks all 31 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 43 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms. External brute-force checks are sanity-only.
