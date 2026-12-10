# Replay — Wave 32.3 (metric dimension of J(n,3) and J(n,4))

Role: **SANITY-ONLY**. Both lower bounds and the k = 4 construction are proved
by hand in `../PROOF.md`; nothing there depends on this computation.

Dependencies: Python 3 and `z3-solver` (`pip install -r review/requirements.txt`;
tested with Python 3.13, z3 5.5).

Command (from the repository root):

```
python3 results/graphs-and-algorithms/wave-32-3-drera-spiga-johnson-triples/checks/sanity_johnson_metric_dimension.py
```

Runtime: about 2 minutes of CPU (6 minutes wall-clock on a shared, throttled
machine); most of it is the J(8,4) computation. Deterministic. Expected output
(verbatim):

```
witness: 8 landmarks (3-subsets) of a 13-set separate all 286 triples
dim J(6,3) = 4; Drera-Spiga Table 1: 4; proved lower bound 4; published upper 12
dim J(7,3) = 5; Drera-Spiga Table 1: 5; proved lower bound 4; published upper 14
dim J(8,3) = 5; Drera-Spiga Table 1: 5; proved lower bound 5; published upper 16
dim J(8,4) = 5; companion lower bound 4
SANITY-ONLY check passed
```

What is checked: the 13-element witness of the proof file is a resolving set
of 8 triples (so dim J(13,3) = 8 with the lower bound); exact metric dimensions
by an unsymmetrised pseudo-Boolean model (every pair of k-subsets must be
separated by a chosen landmark; minimal m found by increasing m), compared with
Drera–Spiga's Table 1 (arXiv:2604.13887) and with the proved bounds. n = 9 for
k = 3 was not completed in the review's time budget and is omitted.

## Original archive replay

Role: **SANITY-ONLY**. Recovered byte-for-byte; not a new check. Run from the repository root with Python 3 (standard library only):

```bash
python3 results/graphs-and-algorithms/wave-32-3-drera-spiga-johnson-triples/checks/johnson_triple_metric_dimension.py
```

Approximate runtime: under one second. Last line: `Integer weights verified for all incidence profiles of sizes 3 through 50.`
The full stdout matched the historical log byte for byte (SHA-256 `049f950ef884b253d4c1fe944a3186246a93bbf7666f67fd5340ca915c558255`).
