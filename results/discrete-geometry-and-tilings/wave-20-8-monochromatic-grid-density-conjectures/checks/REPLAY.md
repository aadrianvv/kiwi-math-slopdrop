# Replay — Wave 20.8

Dependencies: Python 3 (standard library only). Tested with Python 3.13.18, Linux x86-64.
Runtime: under one second each.

From the repository root:

```bash
d=results/discrete-geometry-and-tilings/wave-20-8-monochromatic-grid-density-conjectures/checks
python3 "$d/check_ku_density.py"
python3 "$d/verify_witnesses_from_definition.py"
```

Expected output of `check_ku_density.py` (verbatim):

```text
6-torus marginals: [(2, 2, 2, 2, 2, 4), (3, 3, 2, 2, 2, 2), (2, 3, 2, 2, 3, 2), (2, 2, 2, 2, 3, 3)]
3-cube witness: [(0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 2), (1, 2, 1), (2, 1, 1)]
PASS: five torus witnesses, congruence checks, exact size-six ternary 3-cube
```

Expected output of `verify_witnesses_from_definition.py` (verbatim):

```text
k=6: 14 holes (=2k+2), every toric k-line hit >= 2 times
k=9: 20 holes (=2k+2), every toric k-line hit >= 2 times
k=12: 26 holes (=2k+2), every toric k-line hit >= 2 times
k=15: 32 holes (=2k+2), every toric k-line hit >= 2 times
k=18: 38 holes (=2k+2), every toric k-line hit >= 2 times
PROOF.md 6x6 witness matches the JSON witness
```

Roles: the torus witnesses are THEOREM-CRITICAL for the refutation of Conjecture 5.4; the
exhaustive 3-cube search is THEOREM-CRITICAL only for the exact value D(3,[3]^3)=6/27 (the
refutation of Conjecture 5.6 already follows from the proved bound 8/27 < 1/3); the
congruence loop and `verify_witnesses_from_definition.py` are SANITY-ONLY.
