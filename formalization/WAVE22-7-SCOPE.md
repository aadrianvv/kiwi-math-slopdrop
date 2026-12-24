# Wave 22.7 scope: convex subgraphs inherit a medico vertex

Status: ✅ `KiwiLean.Wave22_7.wave22_7_ranked_closure` proves the complete ranked statement and passes the strict two-module cold replay with 3 allowed-axiom reports.

## Ranked statement and Lean semantics

The ranked row asks whether every nonempty convex subgraph of a graph with a medico vertex is itself 1-median, with the closest-point gate preserving every rooted median.

The formalization uses an arbitrary `SimpleGraph V` and its ordinary `SimpleGraph.dist`. `Between G x z y` is the literal geodesic-interval equation `G.dist x y = G.dist x z + G.dist z y`. `Convex G C` closes every such interval between members of `C`. `Median G r x y z` requires all three appropriate betweenness relations, and `Medico G r` requires a unique median `z` for every `x y`.

For a connected ambient graph, a medico vertex `r`, and a nonempty convex set `C`, `wave22_7_ranked_closure` constructs `g : C` and proves all of the following:

- `g` minimizes ambient distance from `r` over `C`;
- every other nearest point equals `g`, so the closest point is unique;
- `Between G r g x` for every `x : C`, so `g` is the closest-point gate;
- `Medico (G.induce C) g`, so the actual induced subgraph inherits a medico vertex; and
- for every `x y z : C`, `Median (G.induce C) g x y z ↔ Median G r x y z`, preserving every rooted median in both directions.

`induce_dist` proves that distances in the induced convex subgraph agree with ambient distances. No finiteness, medial-graph, or external classification premise is added.

## Verification

From `formalization/` run:

```bash
./replays/check-wave22-7.sh
```

The replay checks source hashes and rebuilds `Wave22_7.lean` and `Wave22_7Closure.lean` from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All three reports use only `propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `native_decide`, and custom axioms are rejected. No ranked obligation remains.
