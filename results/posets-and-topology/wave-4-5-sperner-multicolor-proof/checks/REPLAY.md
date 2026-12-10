# Replay instructions — Wave 4.5 (multicolored Sperner cells)

Both scripts are **SANITY-ONLY** (the proof uses no computation). Standard library only,
Python ≥ 3.8. Run from this `checks/` directory.

| Script | What it tests | Runtime |
|---|---|---|
| `check_sperner_mixed.py` | Regular (Kuhn/Freudenthal) grid triangulations, d ≤ 4, q ≤ 4, first-choice and random admissible labelings: exact t^r-coefficient identity, vanishing for cells with ≤ r labels, the diameter bound for that grid. | < 1 s |
| `check_irregular_triangulations.py` (added 2026-12) | Random irregular triangulations (stellar subdivisions, also on the boundary) of a non-regular simplex, d = 1, 2, 3, random Sperner labelings, exact rationals: the identity, the vanishing, and the theorem's inequality; then counts of cells with ≥ j colours under the first-choice labeling of the grid (ratios to q^(k−j) stay bounded). | ≈ 1 s |

```
python3 check_sperner_mixed.py
python3 check_irregular_triangulations.py
```

Expected output (sha256 of stdout: `2d4eeac5…a1fd4` and `c03149ff…1df` respectively):

```
2,470 labeled top-cell instances checked exactly.
```

```
95 irregular triangulations (d=1,2,3): identity, vanishing and diameter bound all hold
k=3, q=4: cells with >= j colours (j=1..3): [16, 7, 1]  ratios to q^(k-j): [1.0, 1.75, 1.0]
k=3, q=8: cells with >= j colours (j=1..3): [64, 15, 1]  ratios to q^(k-j): [1.0, 1.875, 1.0]
k=3, q=16: cells with >= j colours (j=1..3): [256, 31, 1]  ratios to q^(k-j): [1.0, 1.938, 1.0]
k=4, q=4: cells with >= j colours (j=1..4): [64, 37, 10, 1]  ratios to q^(k-j): [1.0, 2.312, 2.5, 1.0]
k=4, q=8: cells with >= j colours (j=1..4): [512, 169, 22, 1]  ratios to q^(k-j): [1.0, 2.641, 2.75, 1.0]
k=4, q=16: cells with >= j colours (j=1..4): [4096, 721, 46, 1]  ratios to q^(k-j): [1.0, 2.816, 2.875, 1.0]
```

Full hashes: `2d4eeac554c3e6c5e90064df3643c912f507e83135dc87c13a15179c867a1fd4`,
`c03149ffdcc9a2eda349e2b32817cd49b896c894c342dfdeae76c7be2ce041df`.
