# Replay — Wave 10.3

Role of all computation here: **SANITY-ONLY**. The theorem is asymptotic and its proof is
purely mathematical; no step of `PROOF.md` relies on a computer result. The scripts test
finite algebraic identities used by the proof and illustrate the limiting distribution.

Environment: Python 3.13 (standard library) for script 1; Python 3.13 + `numpy` for script 2
(`pip install -r review/requirements.txt`). Run from this entry's directory.

## 1. `replay_random_permanent_lemmas.py` (bundled, standard library)

Exhaustively over all homogeneous `G` in `R_n` (n = 2, 3, 4; p = 3, 5; degrees whose
coefficient space has at most 10 000 elements) checks: the collision equivalence
`x_i G = x_j G  <=>  G maps to 0 under x_j -> -x_i`; `rank T_G >= n - deg G`;
`x_i^2 G = 0` and the value `2[x_S]G` of the quadratic functional at `x_a + x_b`;
and, for `deg G = n-2`, that the top-coefficient bilinear form has rank `rank T_G`.

```
python3 checks/replay_random_permanent_lemmas.py
```

Expected output (runtime < 1 s):

```
2 3 3
2 5 5
3 3 30
3 5 130
4 3 813
4 5 630
```

## 2. `sanity_permanent_distribution.py` (added 2026-12, needs numpy)

Exact distribution of `per(A) mod 3` over all 0/1 matrices for n <= 4, then seeded
Monte Carlo (exact Ryser evaluation mod p in integer arithmetic) for n = 6, 10, 14 in the
Barbados model and for three other entry laws.

```
python3 -I checks/sanity_permanent_distribution.py
```

Expected output (seed 20261210, 4000 trials per row; about 90 s on one core):

```
ryser-vs-bruteforce: 200 random cases agree
exact  p=3 n=1: counts=[1, 1, 0]  P(0)=0.5000
exact  p=3 n=2: counts=[9, 6, 1]  P(0)=0.5625
exact  p=3 n=3: counts=[284, 159, 69]  P(0)=0.5547
exact  p=3 n=4: counts=[34330, 18150, 13056]  P(0)=0.5238
MC     p=3 n= 6 law={0: 0.5, 1: 0.5} trials=4000: freqs=[0.458, 0.2712, 0.2707] TV~0.1247 (1-sigma per cell ~0.0075)
MC     p=3 n=10 law={0: 0.5, 1: 0.5} trials=4000: freqs=[0.3515, 0.3217, 0.3267] TV~0.0182 (1-sigma per cell ~0.0075)
MC     p=3 n=14 law={0: 0.5, 1: 0.5} trials=4000: freqs=[0.329, 0.336, 0.335] TV~0.0043 (1-sigma per cell ~0.0075)
MC     p=3 n=14 law={0: 0.8, 1: 0.2} trials=4000: freqs=[0.857, 0.0727, 0.0703] TV~0.5237 (1-sigma per cell ~0.0075)
MC     p=5 n=14 law={0: 0.5, 1: 0.5} trials=4000: freqs=[0.2045, 0.2055, 0.1973, 0.1867, 0.206] TV~0.0160 (1-sigma per cell ~0.0063)
MC     p=3 n=14 law={0: 0.1, 1: 0.1, 2: 0.8} trials=4000: freqs=[0.4527, 0.2662, 0.281] TV~0.1194 (1-sigma per cell ~0.0075)
```

The sparse law (`P(1) = 0.2`) is still far from uniform at n = 14 (some row is all zero
with probability about 0.47 there, forcing permanent 0); the theorem is asymptotic and gives no
rate, so this is expected and is not evidence against it. Floating-point formatting of
the last digit may differ across numpy versions; the counts are exact integers.
