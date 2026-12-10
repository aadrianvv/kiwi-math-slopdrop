# Replay — Wave 36.4 (all checks SANITY-ONLY)

The proof does not rely on any computation. Both scripts only test it.
Environment used in the verification campaign: Linux x86-64, Python 3.13 (standard
library only), g++ 13.3 (`-O2`, C++17).

## 1. Exact small-case identities (`lis_first_value.py`)

```
cd results/enumerative-combinatorics/wave-36-4-lis-first-value-limit
python3 checks/lis_first_value.py
```

Runtime about 1 s. Checks, for every permutation of size n ≤ 8: the interval inequality
`l[1,n+1]+l[2,n] ≤ l[1,n]+l[2,n+1]` (on each permutation of size n, n ≥ 2); for n ≤ 6 that
inserting a new minimum raises the LIS exactly in the first `R_n` gaps; and, summed over
`S_n`, that the largest first position and largest first value have equal totals,
`E R_{n-1} = n (E L_n - E L_{n-1})`, and `E R_{n-1}` = expected number of positions lying
in every LIS. Expected output (verbatim):

```
1 mean M 1 mean R 1
2 mean M 1 mean R 3/2
3 mean M 7/6 mean R 5/3
4 mean M 31/24 mean R 15/8
5 mean M 167/120 mean R 251/120
6 mean M 359/240 mean R 91/40
7 mean M 671/420 mean R 205/84
8 mean M 2131/1260 mean R 11653/4480
46233 permutations checked
```

## 2. Monte Carlo (`lis_busemann_sim.cpp`)

```
g++ -O2 -std=c++17 -o /tmp/lis_sim checks/lis_busemann_sim.cpp && /tmp/lis_sim
```

Runtime about 10 s. Columns: mean of `M_n/√n` ("mean Y"), its sample s.d., mean of
`R_n/√n` ("mean X"), `P(M_n > √n)` ("tail at 1"), `P(M_n > √n, R_n > √n)` ("joint").
Limits: 0.5963, s.d. 0.672, 1, e^{-1}/2 = 0.1839, e^{-3}/2 = 0.0249. Output with g++ 13.3
(libstdc++'s `std::shuffle` is implementation-specific, so other toolchains give
statistically equivalent but not identical numbers):

```
64 mean Y 0.568963 sd 0.503324 mean X 0.933921 tail at 1 0.139867 joint 0.0148333
256 mean Y 0.573623 sd 0.563998 mean X 0.956902 tail at 1 0.159767 joint 0.0188
1024 mean Y 0.577097 sd 0.605073 mean X 0.9753 tail at 1 0.1703 joint 0.0230333
4096 mean Y 0.585217 sd 0.630158 mean X 0.979686 tail at 1 0.174667 joint 0.0230667
16384 mean Y 0.596113 sd 0.653368 mean X 0.97263 tail at 1 0.1872 joint 0.0262
```

An independent reimplementation used in the campaign review (Fenwick-tree LIS-from-each-
position, not bundled) gave at n = 10^4 (20,000 samples): mean `M_n/√n` = 0.581 (s.e.
0.0045), mean `R_n/√n` = 0.982, `E[R_n M_n]/n` = 0.399 (limit 1 − e·E_1(1) = 0.4037),
`P(M_n > √n)` = 0.175, `P(M_n > √n, R_n > √n)` = 0.0234, and no violation of "the first
point at position `R_n` has value `M_n`".
