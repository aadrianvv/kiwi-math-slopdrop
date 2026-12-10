# Replay — Wave 2.6

## Lean replay

Run `bash formalization/replays/check-wave2-6.sh` from the repository root with the pinned Lean toolchain and mathlib dependencies. Lean checks the exact extreme points and the lattice points in the real convex hulls in dimensions three and four. Removing one extreme point per convex set gives the lower bounds on the finite-family Helly property directly. The tests below reproduce the original computational evidence.

## Python replay

Environment: Python 3.13; the three bundled scripts use the standard library only;
`independent_lift_replay.py` needs `numpy` and `scipy` (qhull). Run from this entry's
directory.

| script | role | runtime |
|---|---|---|
| `checks/06h-Helly-five-dimension-three-replay.py` | THEOREM-CRITICAL (d=3 lower bound) | <1 s |
| `checks/06-Helly-five-replay.py` | SANITY-ONLY (d=4 witness, also proved by hand) | <1 s |
| `checks/06-find-width-lift.py` | exploratory, for the superseded 06b route; not used | <1 s |
| `checks/independent_lift_replay.py` | SANITY-ONLY independent replay, d=3..6 | ~20 s |

```
python3 checks/06h-Helly-five-dimension-three-replay.py
python3 checks/06-Helly-five-replay.py
python3 checks/06-find-width-lift.py
OMP_NUM_THREADS=2 python3 checks/independent_lift_replay.py
```

Expected output (verbatim):

```
48 integer positions checked: 18 exposed vertices and 5 nonvertices
```
```
37 strictly exposed integer vertices; exactly five nonvertex lattice points.
```
```
37 strictly exposed integer vertices; exactly five nonvertex lattice points.
Cubes: 12 best common old vertices: (2, ((1, 1, -1, 0, 0), ((0, 2), (0, 3), (1, 2), (1, 4))), ((1, 1, 0, 0, -1), ((0, 2), (1, 3), (2, 4), (3, 4))))
```
```
d=3: 18 vertices, nonvertices [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 0)]
d=4: P has 37 vertices; nonvertex lattice points are exactly e_0..e_4
Q+ and Q-: 16 lattice points each, all vertices; no common vertex of P
d=5: lifted polytope has 69 = 2^6+5 vertices and exactly 5 nonvertex lattice points
d=6: lifted polytope has 133 = 2^7+5 vertices and exactly 5 nonvertex lattice points
ALL INDEPENDENT CHECKS PASSED
```

Why the d=3 certificate is complete: every facet of a 3-polytope contains three
affinely independent vertices, and the script keeps every plane through three generators
that has all generators on one side, so the resulting inequality system is exactly the
hull; every lattice point of the hull lies in the bounding box it enumerates.
