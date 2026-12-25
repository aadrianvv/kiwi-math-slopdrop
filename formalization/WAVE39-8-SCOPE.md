# Wave 39.8 scope: exact C₄-free extremal number on 70 vertices

Status: ✅ `KiwiLean.Wave39_8.wave39_8_ranked_closure` proves `extremalNumber 70 (cycleGraph 4) = 301` and passes the strict nine-module cold replay with 28 allowed-axiom reports.

## Ranked statement and Lean semantics

The ranked row asks for the exact ordinary, non-induced four-cycle extremal number on 70 vertices. The closure uses mathlib's actual `SimpleGraph.extremalNumber` and `SimpleGraph.cycleGraph 4`, not a custom edge-count abbreviation.

The upper bound is unconditional. `graph_survives` proves that every actual 302-edge graph with at most one common neighbor for each distinct pair satisfies every field of `Survives`: degree range and sum, defect and parity budgets, both preliminary neighbor budgets, all disjoint-cut conditions, and all complementary-cut conditions. Thus `Survives` is a necessary certificate condition, not an extra assumption about the graph.

`no_surviving_profile` then proves `¬ ∃ d : Profile, Survives d` directly. It specializes the complementary cut at degree eight and contradicts `cut_eight_impossible` using the aggregate deficit and odd-high estimates. No external profile enumeration is supplied or needed. The edge-deletion argument reduces any graph with more than 301 edges to an actual 302-edge subgraph while preserving C₄-freeness.

The lower bound is also local. `witnessGraph` is the literal 70-vertex truncated-polarity adjacency table; kernel reduction proves symmetry, loop-freeness, at most one common neighbor for every pair, and exactly 301 edges. `free_cycleGraph_four_iff` transfers the unique-common-neighbor predicate to mathlib's ordinary `cycleGraph 4` subgraph exclusion, and `cycle_four_lower` packages the resulting extremal-number lower bound.

## Ranked boundary

The older C++ degree-profile enumeration and independent polarity scripts are historical cross-checks, not premises of the current closure. General polarity-stability questions and other orders are outside this fixed-order row.

## Verification

From `formalization/` run:

```bash
./replays/check-wave39-8.sh
```

The replay checks source hashes and rebuilds all eight existing modules plus `Wave39_8Closure.lean` from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 28 reports use only `propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `native_decide`, and custom axioms are rejected.
