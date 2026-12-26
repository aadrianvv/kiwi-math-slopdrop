# The 446 routed targets in degree 27: an independent small-source certificate

The original 42 narrow/tall bands have 1,398 witness records. Exactly 446 use an earlier-source route. In the original ordering, 205 of these use degree 19, 109 use 17, 89 use 15, and 43 use 16 (293 distinct earlier target diagrams). None uses the degree-23 option in the general route palette.

For these same 446 actual partitions, the accompanying directed acyclic graph gives both specified exchange sectors of the square of the original irreducible Specht indexed by (8,6,4,3,2,2,1,1). Its terminal rows match the actual original band and row offsets, not just an equal cardinality. It needs no full earlier finite-degree theorem, and does not by itself address the other 952 tall records or the small-height and wide cases.

**Cost.** The 892 signed terminal occurrences use 1,741 binary steps and 87 distinct signed leaf computations. There are 21 pure sign-column leaves, all given by diagonal parity of a self-conjugate Specht. Every leaf above degree 12 is one of these. Only three of the other leaves exceed degree 10, all of degree 11 or 12. Fourteen of the 87 signed leaves are already covered by nine double-sector declarations in the compact-target proof. This leaves 52 new noncolumn leaf signs after reusing them.

**Why a step is valid.** The two children are original occurrences, not assumed positive multiplicities of some abstract product. Each child source may be transposed (without changing the target or sign). Take vertical addition of the sources and horizontal addition of the targets, then optionally transpose the resulting source. Existing signed Specht semigroup theorems identify the new flip sector: it is symmetric if and only if the child sectors agree. In columns, horizontal target addition just concatenates the two column lists and sorts them.

**Independent checks.** The search computes exact character sums by Murnaghan–Nakayama. The supplied checker does not call that implementation: it uses the Jacobi–Trudi alternating sum of Young permutation characters, counting fixed labelled cycle allocations, to recompute both signed integer multiplicities of every leaf. It also checks every edge, both requested signs, every original row, multiplicities and original band offsets. The step and sign-column lemmas come from the actual representation theory. A successful Python run is not an end-to-end Lean receipt.

The 42-band no-duplicate/no-unused-hint statements are independently Lean-checked; the receipt is at `formalization/audit/s0047-middle27/ExactBandCorrespondence-2026-12-26.json.gz`. The finite representation-theoretic DAG itself should be reported as a native result only after its complete leaf, instruction and terminal bindings pass.

To reproduce, first generate the original degree-27 narrow submodules using the bounded source recipe from this branch. Put the generated `KiwiLean/S0047/Middle27SlimBlock2.lean` and `Middle27SlimBlock6.lean` under a worktree W:
```sh
python3 minimize-true-route-witnesses.py --worktree W --formalization formalization --cap 15
python3 independent-signed-tree-check.py --worktree W
```
The search and independent checker take no external mathematics/software dependencies beyond the Python standard library and the specified original repository sources.
