# Replay instructions

Added in the verification campaign (2026-12). Each section belongs to one ranked result. Other scripts in this directory are documented by the reviewers of their entries.

## `verify-quadratic-penultimate-small.py` — P2a (quadratic) and P2b (nominal penultimate)

**Role: SANITY-ONLY.** Neither [quadratic.md](../proofs/quadratic.md) nor [penultimate.md](../proofs/penultimate.md) uses this computation. It tests them on every matroid with at most seven elements.

**What it does.** It is an independent, standard-library implementation:

* It enumerates all non-isomorphic matroids on at most `NMAX` elements by single-element extensions (modular cuts given by linear subclasses of hyperplanes). The counts are checked against OEIS A055545 (1, 2, 4, 8, 17, 38, 98, 306).
* It computes $`g_M`$ by torus localization on the permutahedral fan, using the formula in the proof of Fink–Shaw–Speyer v2, Theorem 3.8. The computation is exact modulo $`2^{61}-1`$ and evaluated at two points, which must agree.
* It validates the implementation:
  * the uniform-matroid formula;
  * $`g_1=\beta`$;
  * $`g(-1)=(-1)^{c}`$;
  * duality;
  * multiplicativity.
* P2a checks:
  * $`g_2\ge0`$ for every matroid;
  * the marked localization identity of `inputs/marked-localization.md` in all degrees;
  * identity (1) of `quadratic.md` in all degrees;
  * $`g_2(M)\ge g_2(M\setminus e)+g_2(M/e)`$ for connected triples;
  * equality with the connected minor when the other minor is disconnected.
* P2b checks:
  * $`g_{d-1}\ge0`$ for every matroid with $`d\ge2`$;
  * for connected $`M`$ with $`2\le r\le n-r`$:
    * $`A(N)=\omega(N^+)`$;
    * the one-ray formula;
    * the crowding zero;
    * the grouping formula (1);
    * the deficit bounds;
    * constancy of $`A`$ on tight sets;
    * occupation transfer (2);
    * nonnegative receiver totals.

**Dependencies.** Python 3 (tested with 3.13), standard library only.

**Command** (from the project directory `projects/speyer-g-polynomial-and-panzer-n2/`):

```
python3 -I checks/verify-quadratic-penultimate-small.py 7
```

**Runtime.** About 56 s wall time on one core of a shared machine. `NMAX=5` takes about 3 s.

**Expected output.** The `n=k done (…s)` lines carry timings. Everything else is deterministic. The verbatim tail is:

```
  (M,e) with both minors connected: identity (1) and quadratic inequality          614
  (M,e) with one minor disconnected: g equality                                    540
  connected 2 <= r <= corank: ray formula                                          91
  groups                                                                           439
  implementation sanity checks                                                     474
  marked-localization identities (all degrees)                                     1154
  matroids with d >= 2: g_{d-1} >= 0 checked                                       407
  matroids: g_2 >= 0 checked                                                       474
  no two disjoint bases: g_{r-1} = 0                                               2
  occupation transfer checks                                                       6
  two disjoint bases: grouping formula and receiver totals                         89
  uniform matroids checked                                                         28
failures: 0
ALL CHECKS PASSED
```

The exit status is 0 on success and 1 if any check fails.

## `verify-crowding-small.py` — P2k (crowding and size-excess two)

**Role: SANITY-ONLY.** Neither [crowding.md](../proofs/crowding.md) nor [top-excess-two.md](../proofs/top-excess-two.md) uses this computation.

**What it does.** It loads `verify-quadratic-penultimate-small.py` as a module and reuses its matroid enumeration and its localization computation of $`g_M`$. Then:
* (a) For every loopless, coloopless matroid and every $`1\le i\le\min(r,c)`$, it checks that $`g_i=0`$ whenever some $`A`$ has crowding $`>c-i`$, or crowding $`=c-i`$ without being a union of components. It also checks $`\mathrm{crowd}_{M^*}(E-A)=\mathrm{crowd}_M(A)+r-c`$.
* (b) For every connected $`M`$ with $`n=2r+2`$, it computes $`D(M,M)`$ by brute force. It compares $`\omega(M)`$ with the vanishing clause and with $`\frac18\sum_{d_P\ge3}(d_P-1)`$ computed on $`D^*`$.

**Dependencies.** Python 3 (tested with 3.13), standard library only.

**Command** (from `projects/speyer-g-polynomial-and-panzer-n2/`):

```
python3 -I checks/verify-crowding-small.py 7
```

**Runtime.** About 9 s. With argument `8`, enumerating the matroids alone takes about 3 min. That run was started in the campaign and passed all levels up to 7 elements, but it was stopped before the 8-element level finished. The rank-3, 8-element case of the size-excess-two formula is therefore **not** machine-checked here.

**Expected output.** The `n=k done` timing lines vary; the rest is deterministic:

```
matroid counts n=0..7: [1, 2, 4, 8, 17, 38, 98, 306]
  crowding certificate present: g_i = 0 checked                57
  excess two: D deficient or disconnected                      3
  excess two: Dilworth-plane formula compared                  5
  no certificate (no claim)                                    485
failures: 0
ALL CHECKS PASSED
```

The exit status is 0 on success.

## `panzer-n2.mjs` — P2d (Panzer's $`N_2`$ for three graph families)

**Role: THEOREM-CRITICAL** for the complete-graph step of [panzer-n2.md](../proofs/panzer-n2.md). It performs the exact simplification of the Laurent polynomial in $`p=e^z`$, $`z`$ that gives the EGF $`(p+p^{-1})/2-1+z-z^2/2`$. It also checks the closed join expression against $`-n(n-3)/2`$ for $`3\le n\le120`$. That expression is a polynomial identity of degree at most 4, so it holds for all $`n`$.

**What it does not check.** The derivative table (the values of $`(f_1)_y,\dots,(f_2)_{yy}`$ after $`x=z`$, $`y=e^z-1-z-z^2/2`$) is hard-coded. In the review (2026-12) the table and the identities for $`Y_1`$, $`Y_2`$ were rechecked symbolically with sympy, and the general two-moment formula for $`N_2`$ was compared with a direct computation of $`g_M`$. The review report `review/reports/p2d.md` §6 has the details.

**Dependencies.** Node.js (tested with 22), no packages.

**Command** (from `projects/speyer-g-polynomial-and-panzer-n2/`):

```
node checks/panzer-n2.mjs
```

**Runtime.** Under 1 s.

**Expected output.**

```
Verified the join coefficient calculations and the formal complete-graph parity EGF.
```

The exit status is 0 on success; any failed assertion throws.

## `verify-clone-terminal-flat-small.py` — P2e (clone recursion, terminal-corank factors, ordinary-flat convolution)

**Role: SANITY-ONLY.** None of [clone-recursion.md](../proofs/clone-recursion.md), [terminal-corank.md](../proofs/terminal-corank.md) and [ordinary-flat.md](../proofs/ordinary-flat.md) uses this computation. It was added in the verification campaign because the replays cited for these notes in `VERIFICATION.md` are not bundled.

**What it does.** It loads `verify-quadratic-penultimate-small.py` as a module and reuses its matroid enumeration and its localization computation of $`g_M`$ and of the local degrees. On every matroid with at most `NMAX` elements it checks:
* **(a)** identity (1) of the clone recursion, for every block of at least two pairwise clones (every subset of every clonal class), including the direct-sum case $`d=a`$. It also checks identity (2) for every independent clone pair with spanning complement.
* **(b)** the two local block factors of the terminal-corank formula:
  * the nonterminal factor $`\sum_b t^b\deg(c_{s-1-b}(\mathcal S_A^*)c_b(\mathcal Q_A))`$, which must equal $`\beta(A)t^{c-1}(1+t)`$, or $`0`$ if $`A`$ has a loop or coloop;
  * the terminal factor $`\sum_b t^b\deg(c_{s-1-b}(\mathcal S_A^*)e_b(q'_A))`$, which must equal $`(-t)^{c-1}`$ for coloopless $`A`$.

  The assembly of these factors over the cones of a stable intersection is not tested.
* **(c)** the all-flat free-extension convolution for every connected matroid and every mark $`p`$, and its point-weighted form.

**Dependencies.** Python 3 (tested with 3.13), standard library only.

**Command** (from `projects/speyer-g-polynomial-and-panzer-n2/`):

```
python3 -I checks/verify-clone-terminal-flat-small.py 7
```

**Runtime.** About 50 s; `NMAX=5` takes under 1 s.

**Expected output.** The `n=k done` timing lines vary; the rest is deterministic:

```
matroid counts n=0..7: [1, 2, 4, 8, 17, 38, 98, 306]
  (a) clone blocks with d < a: identity (1)                      4417
  (a) clone blocks with d = a (direct sum)                       1316
  (a) independent clone pairs with spanning complement: identity (2) 952
  (b) nonterminal block factors                                  471
  (b) terminal block factors                                     305
  (c) all-flat convolution (connected M, mark p)                 1156
  (c) point-weighted form                                        176
failures: 0
ALL CHECKS PASSED
```

The exit status is 0 on success and 1 if any check fails.
