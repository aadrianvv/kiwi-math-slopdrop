# Replays for the exact tools (verification campaign, 2026-12)

All three scripts are **SANITY-ONLY**: the notes they test are proved by hand and use no computation.
They use the Python standard library only. Run them from this directory. The first and third import the
localization code of [`../../checks/verify-quadratic-penultimate-small.py`](../../checks/verify-quadratic-penultimate-small.py)
(validated in the review of the quadratic entry).

| Script | Tests | Command | Result (one core) |
|---|---|---|---|
| [`verify-line-color.py`](verify-line-color.py) | formulas (1) and (2) of [line-color.md](../line-color.md) | `python3 -I verify-line-color.py` | ALL CHECKS PASSED, exit 0, 87 s |
| [`verify-mark-obstruction.py`](verify-mark-obstruction.py) | the flat cover and chunk partition of [mark-obstruction.md](../mark-obstruction.md) at every mark | `python3 -I verify-mark-obstruction.py` | ALL CHECKS PASSED, exit 0, 1 s |
| [`verify-marked-tree-gluing.py`](verify-marked-tree-gluing.py) | the 2-sum step of [marked-tree-gluing.md](../../structured-abstract/marked-tree-gluing.md) | `python3 -I verify-marked-tree-gluing.py` | ALL CHECKS PASSED, exit 0, 75 s |

Expected output, in order:

* `verify-line-color.py` (NMAX = 7): formula (1) on 828 simple rank-two sets $`T`$ in connected matroids on at most seven elements (146 of them whole lines), formula (2) on the 693 of these with spanning complement, all replaced matroids connected; the binary example of the note reproduces $`g_M=5t+12t^2+11t^3+3t^4`$ and the hybrid differences $`(-2,-2,1)`$; 60 random connected binary matroids of rank 3 to 5 on at most 10 elements, one random line each. No failure.
* `verify-mark-obstruction.py` (t = 4, 5): 39 and 48 vertices, 108 and 135 edges, rank 38 and 47, the graph is 3-vertex-connected, and at all 108 and 135 marks every cover and partition property used in the proof holds.
* `verify-marked-tree-gluing.py` (NMAX = 5): 6,216 choices of two connected matroids, two ports and a mark; the absolute and marked 2-sum identities hold in every case. With argument `6` it checks 19,008 choices in about 4 minutes, also without failure.

Not replayed: the scripts cited in the notes (`verify_speyer_line_color_additivity.py`, `search_speyer_line_penultimate_remainder.py`, `verify_speyer_full_first_line_higgs.py`, `verify_speyer_cubic_all_marks_both_ray_fail.py`, and the rational score-equality enumeration behind the 4,750 flags of [two-sweeps.md](../two-sweeps.md)) are not in the repository. The two-ray multiplicity formulas of [full-two-ray.md](../full-two-ray.md) and [two-sweeps.md](../two-sweeps.md), and the disjoint-cap transfer of [disjoint-cap-transfer.md](../../structured-abstract/disjoint-cap-transfer.md), have no bundled check.
