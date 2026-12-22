# Verification scripts (exact integer arithmetic, Python 3, standard library only)

Run them from this folder with any Python 3 (`python3 t1.py`, and so on).

| script | what it checks | expected output (last line) |
|---|---|---|
| `t1.py` | The weighted numerator formula for h(N*) agrees with brute-force enumeration of independent sets, on 300 random weighted linear spaces (at most 13 elements). | `formula checks done, bad = 0` |
| `t2.py` | Own implementation of D′ plus the floor/staircase ideal. It checks closure under divisors, purity and the Hilbert function on PG(2,p), AG(2,p) (p = 2, 3, 5, 7), random restrictions of PG(2,p), and random linear spaces up to 40 points. | `D' + Gamma verified on 552 linear spaces …` (about 7 s) |
| `t3.py 140` | D′ gives valid chains (C1–C3) on **every** numerical datum with board area ≤ 140 that satisfies Lemma 3.1 (a)–(d). The full ideal is also checked when n ≤ 26. | `numeric data satisfying Lemma-1 hypotheses: 140859 all passed: 140859 …` (about 6 min) |
| `t4.py` | U(3,4) with class sizes (1,2,2,2) has h = (1,3,6,7,3). No simple linear space on 7 points has this h-vector, and neither does any numerically admissible line-size multiset. | `... False` |
| `t5.py` | The scaling identity H_{N[c]}(y) = [c]_y^3 H_N(y^c), for c = 2, 3. | `scaling identity failures: 0` |

Modules: `dprime.py` (algorithm D′, chain checks, Theorem 2.1 construction, ideal checks), `brute_h.py`, `spaces.py`.
