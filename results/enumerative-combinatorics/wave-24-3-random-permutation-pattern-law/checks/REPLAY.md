# Replay — Wave 24.3 (all checks SANITY-ONLY)

The proof is computer-free. Environment used in the verification campaign: Linux x86-64,
Python 3.13 (standard library), g++ 13.3.

## 1. Bundled lemma checks (`check_03_random_permutation_pattern_law.py`)

```
cd results/enumerative-combinatorics/wave-24-3-random-permutation-pattern-law
python3 checks/check_03_random_permutation_pattern_law.py      # about 0.3 s
```

Checks: the one-coordinate order bound `h! 4^(r+c) c! C(h+c,c)` on seven small path
configurations; the product formula for the no-descending-swap fraction whenever the
close-pair supports (a,b ≤ 2) are disjoint (n ≤ 7); that every subset with a descending
swap at a close pair with a,b ≤ 2 is non-canonical (all permutations with n ≤ 6); the mean bound `2(n-a)(n-b)/(n(n-1)) ≤ 2`; the
repeated-anchor-gap deficit bound. Expected output:

```
13080 literal coordinate orders, 18 independent-support identities, 16910 canonical pattern representatives checked
11000 repeated-anchor-gap deficit bounds checked
```

(16910 = Σ_{n=2}^{6} Σ_π X_n(π) = 6 + 28 + 178 + 1474 + 15224, matching item 2.)

## 2. Moments and the Section-1 reduction (`pattern_law_mc.cpp`, added in the campaign)

```
g++ -O2 -std=c++17 -o /tmp/plmc checks/pattern_law_mc.cpp
for n in 3 4 5 6 7 8 9; do /tmp/plmc exact $n; done      # about 1 min (n = 9 dominates)
/tmp/plmc mc 12 4000 1; /tmp/plmc mc 16 1000 2; /tmp/plmc mc 20 200 3   # a few minutes
```

`exact n` enumerates S_n and all 2^n subsets (empty pattern counted). Expected output:

```
n=3 perms=6 sumX=28 sumX2=132 E[X]/2^n=0.583333 Var/4^n=0.003472
n=4 perms=24 sumX=178 sumX2=1342 E[X]/2^n=0.463542 Var/4^n=0.003554
n=5 perms=120 sumX=1474 sumX2=18562 E[X]/2^n=0.383854 Var/4^n=0.003714
n=6 perms=720 sumX=15224 sumX2=333212 E[X]/2^n=0.330382 Var/4^n=0.003835
n=7 perms=5040 sumX=189524 sumX2=7450252 E[X]/2^n=0.293781 Var/4^n=0.003916
n=8 perms=40320 sumX=2767428 sumX2=200503396 E[X]/2^n=0.268112 Var/4^n=0.003995
n=9 perms=362880 sumX=46369306 sumX2=6312078310 E[X]/2^n=0.249573 Var/4^n=0.004068
```

`mc n S seed` samples S permutations and reports the mean and second moment of
X_n/2^n, the same for the fraction of subsets with no descending swap ("noSwap"), the
mean and maximum of their difference (the proof gives O(1/n)), and the mean of
∏_{i<j}(1-2^{-(a+b)}). Output with g++ 13.3 (`std::shuffle` is implementation-specific):

```
n=12 S=4000 E[X/2^n]=0.21572 E[(X/2^n)^2]=0.05098 Var=0.00444 | E[noSwap]=0.23843 Var=0.00548 | mean gap noSwap-canon=0.02271 max=0.09448 | E[prod over pairs]=0.20464
n=16 S=1000 E[X/2^n]=0.19863 E[(X/2^n)^2]=0.04375 Var=0.00430 | E[noSwap]=0.21691 Var=0.00513 | mean gap noSwap-canon=0.01828 max=0.06696 | E[prod over pairs]=0.18727
n=20 S=200 E[X/2^n]=0.18544 E[(X/2^n)^2]=0.03926 Var=0.00487 | E[noSwap]=0.20018 Var=0.00553 | mean gap noSwap-canon=0.01475 max=0.04859 | E[prod over pairs]=0.17395
```

Reading: the limits are E Y = e^{-2} = 0.1353 and Var Y = 0.004558. At finite n the
close-pair means are 2(n-a)(n-b)/(n(n-1)), which predicts
E X_n/2^n ≈ exp(-2(n-2)^2/(n(n-1))): 0.256 (n=9), 0.220 (n=12), 0.195 (n=16),
0.182 (n=20), in line with the table. The mean gap noSwap − canonical decays like
0.3/n (0.0227, 0.0183, 0.0148 at n = 12, 16, 20), as Section 1 predicts.
