# Replay — Wave 36.5

Role: **SANITY-ONLY**. The theorem's proof in `../PROOF.md` uses no computation.

Environment: Python 3.13, `sympy`, `numpy` (see `review/requirements.txt`).
Run from this entry's directory.

```
python3 checks/permutohedron_distortion.py          # ~3 s
OMP_NUM_THREADS=2 python3 checks/weighted_gap_certificate.py   # ~3 s (n <= 6)
OMP_NUM_THREADS=2 python3 checks/weighted_gap_certificate.py 7 # optional, ~4 min, 5040x5040 eigenproblems
```

Expected output (verbatim):

```
2 1 nontrivial pairs relative to identity, only reversal is tight
3 5 nontrivial pairs relative to identity, only reversal is tight
4 23 nontrivial pairs relative to identity, only reversal is tight
5 119 nontrivial pairs relative to identity, only reversal is tight
6 719 nontrivial pairs relative to identity, only reversal is tight
7 5039 nontrivial pairs relative to identity, only reversal is tight
8 40319 nontrivial pairs relative to identity, only reversal is tight
9 362879 nontrivial pairs relative to identity, only reversal is tight
weighted path top-degree identity confirmed through degree 20
```

```
n=2: gap 2 (mult 1), eigenspace = span v(pos of label), certificate PSD with kernel dim 2, distortion^2 = 1
n=3: gap 2 (mult 2), eigenspace = span v(pos of label), certificate PSD with kernel dim 3, distortion^2 = 9/4
n=4: gap 2 (mult 3), eigenspace = span v(pos of label), certificate PSD with kernel dim 4, distortion^2 = 18/5
n=5: gap 2 (mult 4), eigenspace = span v(pos of label), certificate PSD with kernel dim 5, distortion^2 = 5
n=6: gap 2 (mult 5), eigenspace = span v(pos of label), certificate PSD with kernel dim 6, distortion^2 = 45/7
ALL CHECKS PASSED
```

The eigenvalue checks in `weighted_gap_certificate.py` are floating point (tolerance
1e-8); the distortion values are exact rationals. In the verification campaign the same
spectral checks were also run for n = 7 (gap 2, multiplicity 6, certificate kernel
dimension 7).
