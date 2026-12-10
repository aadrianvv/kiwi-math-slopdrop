# Replay — Wave 5.7

No computation is theorem-critical; the check is SANITY-ONLY.
Dependencies: Python 3, standard library. Tested 2026-12-10, Linux x86-64, Python 3.13.18.
Runtime: under one second.

From the repository root:

```bash
python3 partials/wave-5-7-steiner-sparsifiers-bounded-treewidth/checks/check_steiner_width.py
```

Expected output (verbatim; fixed seed 6593):

```text
Verified the construction on 70 tree decompositions and 1100 exact terminal subsets.
```

What it does: generates 70 random tree decompositions (4–8 bags, each new bag sharing a random
subset of its parent bag), takes the graph whose edges are all pairs inside bags, picks 2–5
terminals, builds exactly the sparsifier of the proof (core bags = home bags plus branching
nodes of the minimal subtree; pieces = components of T minus the core grouped by their core
neighbours; one minimum local Steiner tree of size at most L per interface subset), and
asserts that the exact Steiner optimum (brute force over Steiner-point sets) is unchanged for
every subset of the terminals.
