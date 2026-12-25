# Wave 32.6: exact PSD zero forcing and treewidth for Steiner triple systems

Status: ✅ `KiwiLean.Wave32_6.wave32_6_ranked_closure` proves the complete ranked statement and passes the strict ten-module cold replay with 10 allowed-axiom reports.

## Ranked statement and Lean semantics

For every finite `TripleSystem P B` with `3 ≤ Fintype.card P`, the closure proves:

```text
psdNumber D.graph = Fintype.card P - 2
HasFiniteTreewidth D.graph (Fintype.card P - 2).
```

`TripleSystem` contains actual three-element blocks and an exact unique block for every distinct pair of points; `D.graph` is the point–block incidence graph on `P ⊕ B`. The theorem is universe-polymorphic over a common universe for `P` and `B`, with the usual finite/decidable-equality typeclasses and no additional mathematical hypothesis.

`psdNumber` is the minimum cardinality of an initial blue set that reaches `Finset.univ` through actual `PSDForces` steps. A `PSDMove` requires a blue forcer, a white target, adjacency, and uniqueness of that forcer's neighbor in the target's white-component reachability class. `Away.iff_induce_reachable` identifies this custom reachability predicate with mathlib reachability on the induced white subgraph.

The lower bound constructs a monotone haven directly and proves that every smaller initial set leaves a white vertex. The upper bound proves that all but two points form a PSD forcing set using pair uniqueness and the common block. No external zero-forcing inequality or finite search is assumed.

`HasFiniteTreewidth G k` contains both sides of the exact value: an actual finite tree decomposition with every bag of size at most `k+1`, and, for every finite actual tree decomposition, a bag of size at least `k+1`. `TreeDecomp` includes the tree, vertex/edge coverage, and connected-support fields. The lower bound orients decomposition edges using the locally constructed haven; the upper bound gives explicit core and leaf bags. The proof does not assume a treewidth-versus-zero-forcing theorem.

## Ranked boundary

The neighboring minimum-semidefinite-rank questions are outside this row and are not claimed. The random Python sanity check is not a premise. The ranked finite-system statement has no independent-universe quantifier; the closure records the existing common-universe signature rather than disguising it.

## Verification

From `formalization/` run:

```bash
./replays/check-wave32-6-steiner-psd.sh
```

The replay checks source hashes and rebuilds all eight support modules, `Wave32_6SteinerPSD.lean`, and `Wave32_6Closure.lean` from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 10 reports use only `propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `native_decide`, and custom axioms are rejected.
