# Replay — Wave 15.7

Role: **SANITY-ONLY** (the proof in `../PROOF.md` uses no computation).
Environment: Python 3.13, standard library only. Run from this entry's directory.

```
python3 checks/replay_disjoint_convex_curves.py     # ~35 s
```

Expected output (verbatim; the generator is seeded):

```
PASS: 9523 intersecting-hull/disjoint-arc pairs, including 4959 with both boundary types in overlap
```

What it tests: the Claim of Section 1 (inside an open cell of the arrangement of chord
lines and lines through pairs of boundary-intersection points, two hulls cannot both have
boundary inside the other) on random transversal configurations of two convex polygons
with disjoint "arcs". Degenerate touchings are skipped, so it is not a proof.
