# Replay — Wave 5.6 (Elizalde–Noy Question 7.2)

Role: **SANITY-ONLY** — the proof is pure mathematics (all shift sets are verified by hand in
`PROOF.md`). Environment: Python 3 (tested with 3.13), standard library only. Run from `checks/`.

```
python3 check_consecutive_not_entire.py      # ~25 s
```
Expected stdout (sha256 `da88c2c091c1c4fad71a0adebbe51331b4e6287201e46115631e62a001d925f6`):
```
Verified the shift set, 19 periodic constructions, and 2 exact length-9 clusters.
Verified exact odd-shift sets and periodic windows for 19 inflated patterns.
Verified the density-one construction on 233 pattern lengths below 250.
```
(233 = the 244 lengths 6 ≤ m ≤ 249 minus the 11 with m − 1 ∈ {2^s, 3·2^s}.)

```
python3 independent_series_check.py 14       # ~35 s; added by the verification campaign
```
Expected stdout (sha256 `2fb0a82f54e664e6be63e1906b74cf52b28d021c50370113f44b8b1335fb75ff`):
```
shift set [3, 5]
alpha_n: [1, 1, 2, 6, 24, 120, 719, 5026, 40152, 360866, 3603640, 39584925, 474358639, 6158088326, 86093366800]
omega coefficients * n!: [1, -1, 0, 0, 0, 0, 1, 0, 0, -2, 0, -105, 5, 0, 2198]
checked: 1/P = 1 - z - R(-1,z) through z^14, no cancellation, omega(0,-z) has nonnegative coefficients
l=1 n=9 linear extensions=2  prod n_i! lower bound=2  8^-n*n! = 0.0027
l=2 n=17 linear extensions=19824  prod n_i! lower bound=768  8^-n*n! = 0.158
```
The avoidance counts come from a transfer method on the ranks of the last five entries, independent
of the cluster computation; the agreement checks Elizalde–Noy Theorem 1.1, the sign parity, and the
nonnegativity of ω(0,−z) used for Pringsheim's theorem, on the first coefficients only.
