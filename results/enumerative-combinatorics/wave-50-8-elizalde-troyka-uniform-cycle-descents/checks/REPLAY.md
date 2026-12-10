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


## Lean proof of Conjecture 5.1

From `formalization/`, run the following using the pinned toolchain.

```bash
bash replays/check-wave50-8.sh
```

The theorem `KiwiLean.Wave50_8.uniform_cycle_fraction` proves convergence to
zero of the maximum of `|n βcyc / β − 1|` over nonempty proper subsets of the
one-based cut positions. Both counts range over permutations of `Fin n`; the
cycle count requires a single orbit on all positions.

The proof first counts rooted cycles by primitive words of prescribed content.
It inverts the period count using Möbius inversion, then applies inclusion–exclusion
to recover the exact descent set. For each divisor `d ≥ 2`, a separate counting
argument proves `floor(sqrt n) · β(n/d,I/d) ≤ 2 · β(n,I)`. It inflates a
smaller permutation into consecutive blocks of size `d`. In its inverse word,
every break between non-neighbouring positions allows a legal swap. With few
breaks there is a long run of neighbouring positions, and an exterior letter
can move through that run. The order of first or last occurrences of the
block labels recovers the smaller permutation. The two possible decoding rules
account for the factor of two. A subpolynomial divisor-count bound gives the
uniform limit.

The sharp theorem `KiwiLean.Wave50_8.sharp_uniform_cycle_error` gives a real
constant C and an eventual bound 1/n + C/n² for the actual maximum. It
also gives equality with 1/(n−1) at every sufficiently large odd n.
The descent set {1} gives the lower bound at every n ≥ 3.

The proof compares a sampled descent class on m = n/d positions with its
fine class on n positions. At a turn with a and b positions on either side,
deleting the turning vertex gives at most m times a binomial shuffle count
times the two side counts. In the fine word, placing the corresponding
d-position block at an extreme allows every shuffle of its two sides.
For a long middle run the proof counts shuffles with its boundary blocks
fixed. Single endpoint descents and their complements are treated separately.

These counts bound the half-size term by 1/(n−3), the third-size term by
C₁/n², and each remaining nontrivial sampled term by C₁/n³, uniformly.
Trivial samples have count one. If all fine cuts lie near the endpoints up
to complement, the signed Möbius sum cancels except for the unit term and
a possible half-size correction. This cancellation and the singleton count
give the exact odd maximum. The finite sanity checks above are independent
of the Lean proof.
