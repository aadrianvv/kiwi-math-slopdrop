# Degree 27: exact source-cone reduction (native replay underway)

**Target kept fixed.** For every tableau of the prescribed degree-27 source
`(8,6,4,3,2,2,1,1)`, prove the original `OptimalSplitSource` proposition.
The 3,010 source conjugacy classes in the difficult new two-column edge and
the true S21 rectangular donor are not approximated by a different representation.
Those two endpoint obligations passed independent native checks before this reduction:
[27 edge](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/86ff0dc3975fdb5372a003f8d01ce05cb56dd3f0), [21 rectangle](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/79fe831127429f7302a0055034e0049932e731a7).

## What was pruned

1. Read the actual 37 routes, rather than asking for all earlier degrees through 24.
   Each removable column list has mass at least four. The possible starts are just
   degrees 15 (19 routes), 16 (5), 17 (7), 19 (5), and 23 (1).
   The ordinary strip donor also has degree 23. The five existing full source
   theorems are therefore sufficient; no complete degree-24 or degree-25
   assumption is needed.
2. On the explicit finite packet tests, retain the pointwise rank inequality
   for every row and subset in the original two-colour slot proof. Every
   accepted packet uses this disjunct. The alternative large-radius clipping
   certificate is never called. Keep the actual integral slot construction.
3. For exactly four, five and six rows, use the degree-27 branch of each
   existing boundary proof. For the rectangle joins use the original exact
   small packets, not unrelated enlarged staircases. The tagged scan still
   enumerates genuine Young diagrams, not formal row vectors only.

All isolated statements are in a distinct namespace; no canonical module, cache,
hypothesis or numeric table has been silently replaced. The source generator
reuses the existing literal rows and proof bodies. Its manifest records the
SHA-256 of every original and generated file. The graph manifest separately
covers every dependency.

| Scope | Original proof graph | Narrow proof graph | Still cold, original → narrow |
|---|---:|---:|---:|
| Kiwi S0047 modules | 1,680 | 729 | 1,221 → 284 |
| All locally replayed sources, including pinned external representations | 1,961 | 1,008 | 1,235 → 296 |

There are 25 isolation/endpoint sources, replacing 976 original S0047 dependencies.
The remaining 704 S0047 dependencies are common to both paths. This is a
**76.74% drop in cold S0047 modules** at this snapshot; it measures proof-build
work, not percent verification of the full ranked statement.

## Reproduction

In a checkout containing the pinned original finite-degree dependencies and the
S21/S27 checked additions, use `make-slim-degree27.py --formalization formalization
--output-root scratch --broad-source Middle27SparseComplete.lean`.
The supplied broad-source adapter is a small term composing the actual S21 and S27
lemmas with the original degree-27 theorem. The generated endpoint is
`KiwiLean.S0047.Middle27OriginalComplete.degree_27_optimal`.
The additional comparison tool `slim-graph-manifest.py` accepts multiple ordered
`--root` source paths, an `--objects` root and `--out` for the compressed census.
The source-cone report does not claim that unchecked files have passed native Lean.
