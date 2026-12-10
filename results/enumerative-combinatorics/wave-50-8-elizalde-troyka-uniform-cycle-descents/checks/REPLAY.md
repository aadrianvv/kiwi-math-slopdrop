# Replay — Wave 50.8 (Elizalde–Troyka Conjecture 5.1)

Role: **SANITY-ONLY** (the proof uses no computation). Added by the verification campaign (2026-12).
Environment: Python 3 (tested with 3.13), standard library only. Run from this `checks/` directory.

```
python3 sanity_cycle_descent.py 40     # ~85 s on one core
```

What it asserts (an `AssertionError` would stop it):
- n = 3..9: β_n(I) by brute force equals the inclusion–exclusion formula; n·β_n^cyc(I) equals
  Σ_{d|n} μ(d)·χ_I(g_d) with χ_I(g_d) = (−1)^{|I|−|I/d|} β_{n/d}(I/d) (Elizalde–Troyka Thm 3.1(c)).
- n = 5..40, every λ ≠ (n),(1^n), every d | n, d > 1: the Fomin–Lulov inequality
  |χ^λ(g_d)|^d · n! ≤ (m!·d^m)^d · f^λ (exact integers).

What it prints: for n ≤ 9 the exact max over ∅ ≠ I ⊊ [n−1] of |nβ^cyc/β − 1| beside 1/(n−1); for
5 ≤ n ≤ 40 the largest normalized irreducible error on and off the low-degree list, whether all
off-list errors are below 1/(n−1), and whether every off-list degree is ≥ n(n−1)(n−5)/6.

Expected stdout sha256: `7fb48fa5f98674aa281edf30ba0003b6b94ef961c3d19d9cb94454ca761610fb`. Key lines:
```
 n=6 max_rel_err=2/5  1/(n-1)=1/5  I={1}: 1/5
 n=9 max_rel_err=1/8  1/(n-1)=1/8  I={1}: 1/8
 n=14 max_on=4/39         max_off=8.625e-02 (at (2, 2, 2, 2, 2, 2, 2))  1/(n-1)=7.692e-02  off<1/(n-1): False  min_off_dim>=n(n-1)(n-5)/6: True
 n=15 max_on=1/14         max_off=1.429e-02 (at (12, 3))  1/(n-1)=7.143e-02  off<1/(n-1): True  min_off_dim>=n(n-1)(n-5)/6: True
 n=40 max_on=1/37         max_off=2.331e-03 (at (36, 4))  1/(n-1)=2.564e-02  off<1/(n-1): True  min_off_dim>=n(n-1)(n-5)/6: True
```
Every line from n = 15 to n = 40 reports `off<1/(n-1): True` and `min_off_dim>=n(n-1)(n-5)/6: True`.
