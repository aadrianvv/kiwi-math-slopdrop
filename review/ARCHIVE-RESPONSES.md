# Archive responses and merge preflight

Scope: first review checkpoint, not a completed repository audit. Replays listed here were run on Linux with Python 3.12.16 and GCC 14.2.0, using files matched to the Git blobs at `8fbb5da8` unless marked as recovered. The review ledger still describes the scope of the written review.

## Responses

| Request | Disposition |
|---|---|
| A, Wave 9.6 | **Found.** [Original companion script](../results/graphs-and-algorithms/wave-9-6-odd-few-color-cycle-full-proof/checks/replay_odd_cycle_full.py). Replayed unchanged; full output matches the historical log. The separate independent replay remains bundled. |
| A, Wave 32.3 | **Found.** [Original independent script](../results/graphs-and-algorithms/wave-32-3-drera-spiga-johnson-triples/checks/johnson_triple_metric_dimension.py). Replayed unchanged; full output matches the historical log. It checks the recovered search witness; it does not rerun the witness discovery. |
| B1, Wave 55.6 | **Confirmed.** [Published Nathanson §4 Problem 4.1](https://doi.org/10.1017/S0004972726101270) is [arXiv v3 §4 Problem 3](https://arxiv.org/html/2512.23574v3#S4). Restored both locators without changing the fixed-`ℤ` scope. |
| B2, Wave 41.4 | **Confirmed.** [Stankova, EJC 14 (2007), #R56](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r56); §6.3, Conjecture 1. |
| B2, Wave 19.1 | **Confirmed authorship.** [Elia–Kim–Supina](https://doi.org/10.1007/s00026-023-00673-z), not Clarke et al. This does not resolve the separate unidentified October reference. |
| C, Wave 59.7 | **Confirmed invocation.** Use `python3 checks/tree-diameter-prufer.py 6`. [Replay guide](../results/graphs-and-algorithms/wave-59-7-tree-diameter-distance-query-optimality-counterexample/checks/REPLAY.md) records the verified six- and seven-vertex commands. |
| C, P2 first attachment | **Reproduced and scoped.** The old exploratory probe fails on a non-3-connected input; see below. Its assertion has not been removed or presented as a pass. |

Unlisted requests remain open. No unbundled assertion is being treated as an independent replay. Missing optional checks and citations awaiting better provenance are not represented as a defect in a written proof.

## Speyer first-attachment failure

Running `explore_speyer_two_triangles_first_attachment.py` reproduces the assertion before the seeded score sampling. With the shared point restored, the binary columns are `[1,2,3,4,5,8,16,25,32,64,75,88,112,121]`. Their only triangles are `{1,2,3}` and `{1,4,5}`. The failing type-2 probe tries the pair `{4,5}` on the flag with lower set `{32,112,121}` and upper set `{32,64,75,88,112,121}`. The two ordinary factors are initially `(1,1)`; the promoted probe gives `(0,1)`.

The rank of `{4,5}` in the original binary matroid is 2, the rank of its complement is 6, and the total rank is 7. Both sides have at least two elements, so the connectivity value is `2+6−7=1`: a 2-separation. This is outside the 3-connected hypothesis of the [retained shared-triangle argument](../projects/speyer-g-polynomial-and-panzer-n2/rank-seven-conditional/speyer-rank-seven-shared-two-triangle-quintic-complete-2026-12-04.md). The repro is evidence against the unfiltered old probe, not a disproof of that case or a certification of the lower-connectivity reduction or the broader quintic argument.

## Pinned replay outcomes

| Entry | What was actually replayed |
|---|---|
| Wave 41.4 | Bundled local peaks, independent Young-board pass through six dots, and rule classification. |
| Wave 51.7 | Both exact C++ exclusions and the explicit Python witness check. Optional Z3 rerun not repeated. |
| Wave 39.8 | Bundled and independent degree/cut certificates: no 302-edge profile survives; both 301-edge witness checks pass. |
| P1c / P1f | Three determinant/regularity replays and the exact all-coarsenings replay: 4,139 partitions, 271,249 assignments, 155 separated assignments. |
| Wave 14.4 | Both bracket certificates and independent source-link identities. |
| Audit A3 | The four exact exceptions plus the independent 3,640-case sweep. |
| Wave 20.8 / Wave 2.6 | Both grid-density replays and all four lattice-Helly replays. |
| P3a | Exact onset certificate and independent positive-weight sanity replay. |
| Wave 59.7 | Six-vertex Prüfer and strategy replays, plus the seven-vertex independent C++ run. |

These are targeted reruns, not the generic 241-script no-argument smoke sweep and not additional line-by-line reviews.
