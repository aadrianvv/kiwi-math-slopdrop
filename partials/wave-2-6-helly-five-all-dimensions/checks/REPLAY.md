# Replay — Wave 2.6

## Lean replay

From the repository root, run `bash formalization/replays/check-wave2-6.sh` with the pinned Lean toolchain and mathlib dependencies. The script builds [the complete theorem](../../../formalization/KiwiLean/Wave2_6Complete.lean), checks each contributing module with warnings as errors, and checks the printed axioms.

Lean proves both extrema for every retained dimension. The lower bound uses the explicit 18-vertex three-dimensional hull and the opposite-orthant lift of the 37-vertex four-dimensional hull. The upper proof starts with a minimal convex subfamily and separates the unwanted lattice points in a finite box. Moving the separating cuts outward gives distinct contact points. The midpoint of any distinct same-parity pair of contacts or common points is a common point. Counting the parity classes gives the upper bound, including the refinement to 18 in dimension three.

This argument proves the upper bound directly from the finite-family definition. The written proof in `../PROOF.md` uses the published recurrence and the known four-point value. The Python programs reproduce the original computational evidence.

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
