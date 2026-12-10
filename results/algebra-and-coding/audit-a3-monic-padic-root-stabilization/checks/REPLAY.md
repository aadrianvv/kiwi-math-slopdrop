# Replay — Audit A3

Python 3.13, standard library only (`fractions`, `functools`, `itertools`). Exact rational
arithmetic throughout. Run from this entry's directory.

## 1. THEOREM-CRITICAL: `verify-monic-sharp-onset.py`

The proof handles the binary exceptional range `p = 2, q < e < 2q` analytically for
`q >= 64`. For `q < 64` this script enumerates every exceptional triple `(q, e, k)` with
`kappa_{e+q} <= k < kappa_e + e - q` (where `kappa_n = v_2((n-1)!)`), asserts there are
exactly 29, skips those satisfying the three conditions of the uniform argument
(`r-b >= kappa_q`, `r <= kappa_q + q`, `v_2((L-1)!) < r-b` with `r = k-q`, `b = 2q-e`,
`L = ceil(3q/2)`), and for the remaining four evaluates `m_q(k+e)/m_q(k)` from the exact
binary recurrence `m_d(t) = (1/2) max(m_d(t-d), m_a(t-a) + m_{d-a}(t-d+a))` and asserts it is
at most `q/d`. Nothing is hard-coded except the expected list of exceptional triples,
which is itself asserted.

```
python3 checks/verify-monic-sharp-onset.py
```

Expected output (runtime < 1 s):

```
3 5 4 5/16 3/8
5 9 10 3/10 5/14
11 21 26 35/138 11/32
11 21 27 23/86 11/32
```

## 2. SANITY-ONLY (added 2026-12): `sanity_bruteforce_and_sweep.py`

Independent implementation (general `p`, partitions into at most `p` parts by a knapsack).
(a) brute force over all monic polynomials mod `p^k` for 36 small `(p, d, k)` against the
recurrence; (b) the theorem's iff statement for `p = 2, 3, 5, 7`, `d <= 24, 18, 14, 12`,
`0 <= k <= 70, 50, 40, 36`; (c) recount of the 29 triples and the four direct cases.

```
python3 -I checks/sanity_bruteforce_and_sweep.py
```

Expected output (about 2 s):

```
(a) brute force agrees with the recurrence in 36 cases
(b) iff statement holds in all 3640 (p,d,k) sweep cases
   direct case (3, 5, 4) ratio 5/16 q/d 3/8
   direct case (5, 9, 10) ratio 3/10 q/d 5/14
   direct case (11, 21, 26) ratio 35/138 q/d 11/32
   direct case (11, 21, 27) ratio 23/86 q/d 11/32
(c) 29 exceptional triples with q<64; 4 need the direct check
```

## Lean replay for Question 2

From the repository root with the pinned Lean toolchain and mathlib cache available, run

```sh
bash formalization/replays/check-audit-a3.sh
```

The script builds the dependencies, checks each Audit A3 source with warnings as errors, and checks the axiom reports. The headline is `KiwiLean.AuditA3.sharp_onset`. The binary certificate supplies a table of candidate counts. Lean proves the upper inequality for every admissible split and attainment by some split at each required table entry. Induction identifies the entries with the actual polynomial maxima. The Python scripts above provide independent replays.
