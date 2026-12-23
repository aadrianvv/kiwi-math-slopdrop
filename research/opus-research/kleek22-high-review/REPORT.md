# Referee report: `kleek22-high` (Klee's K22, affine case, n >= 3)

*AI-generated referee report. Neither the proof nor this report has been peer reviewed by a human.*

Object: `research/opus-research/kleek22-high/PROOF.md` (sha1 26bc8f0f...). Claim, with N = r+1: A^f(n,r) = xi^{a,f}(n,r) = ceil(nN/(n+1)),
except possibly for (E) N = k(n+1), 2 <= k < (n-2)/2, where the value is kn or kn+1.

## 1. Verdict

| Part | Verdict |
|---|---|
| n = 3 | correct, no gap found |
| n = 4 | correct, no gap found |
| n = 5 and 6 | correct, no gap found (Section 6 is needed there for the author's gluing) |
| general n outside (E) | correct, no gap found |
| part (b), the cases (E) | correct as stated, but **not sharp**: see Section 3 |
| Section 8, second remark (simplex functionals must be affinely independent) | **wrong** (the text marks it as heuristic; the Theorem does not use it) |

**New, by the referee and not yet refereed by anyone else:** replacing the gluing of Section 7 by the one in Section 3 below removes the
exceptional set. It gives A^f(n,r) = xi^{a,f}(n,r) = ceil(n(r+1)/(n+1)) for **all** 2 <= n <= r, and makes Lemma 4 and Section 6 unnecessary.

## 2. Step by step

I rederived every step by hand.

**Statement.** ceil(nN/(n+1)) = N - floor(N/(n+1)). For r < 2n+1 this is N-1 = r, as in Klee's Theorem 4.2 (read in the Acta paper: n(r+1)/(n+1) <= xi^{a,f} <= r,
proper sections, arbitrary convex bodies). For n = 2 it is ceil(2N/3), the refereed plane case. N = n+1 gives n; N = n+2 gives n+1.
The upper bound is a polytope, the lower bound holds for bodies, so both functions are determined. (10) is equivalent to dim E_0 >= 2, and (E) is exactly its
complement for k >= 2: empty for n <= 6, only k = 2 for n = 7, 8. In (b), N+1 = k(n+1)+1 has s = 1, so the dimension is kn+1.

**Section 1.** Fine for polytopes (P is taken full-dimensional). For bodies it is Klee's theorem.

**Section 2.** (1) gives phi^{-1}(P_C) = Q_U exactly, so there are no extra facets, and phi(0) = lambda > 0 gives properness. The sign remark may lower the rank when a column is zeroed; the rank argument in Section 4 covers this.

**Section 3 (compactness).** What is proved over K: every N-tuple over K that satisfies (2) *over K* is covered by one chart with rational entries and weights below an integer. For a fixed chart and bound, "covers" is
a first-order formula in U, so Los's theorem transfers it. There are countably many pairs (chart, bound), so a diagonal sequence contradicts nonexistence of a finite subfamily. No limit polytope is ever taken: nearly coinciding facets, vanishing facets and
combinatorial jumps are all inside the single statement over K, where the standard parts may coincide. Non-simple polytopes and parallel facets are ordinary points of the family. (2) passes to standard parts because max u_i.v >= 1/n for real unit v. No gap.

**Section 4.** Removal, weights, extension property, rank and criterion are correct. The earlier blocks have pivots in later blocks or in W, so replacing (B, T_{k-1}) does not disturb them. Case 3: the corrected coefficient identity is right; alpha_b infinitesimal is harmless, because only positivity
and finiteness of alpha'_b are used, and beta_{y1} < 0 is used only through its sign. This is the only use of convex position besides m >= 2.

**Lemma 3.** A chord y_j -> x_m closes the cycle x_m..x_j, and x_j -> y_m closes a cycle that skips x_{j+1}..x_m; both are shorter and still have only infinite B-vertices. So the two minors have one nonzero standard entry per row and column, |det B'| changes by a unit and |det C'| by an infinite factor. Correct.

**Lemma 4.** (6), i != y_j, |M| = n, and theta(y_l) != 0 are right. The relation r stays "heavy" at x or y_l: if tau_x is infinitesimal, the rows x_1..x_l are triangular in the columns y_1..y_l, and vanishing at y_l, y_{l-1},..,y_1 kills all tau. Correct.

**Section 6.** The induction compares exact coordinates; a_i > 0 holds because the support is all of M. The other points i in C have standard part concentrated on x, with chi = 1. The contradiction with 0 in the interior is correct.

**Section 7.** Lemma 5 is right (mu first, then nu). In Proposition 6 the V_m-component of a block of another type is only that of b, of size <= epsilon, and c_s is orthogonal to every V_m. The truncation z_i <= c' does not cut phi(Q), and phi(0) is interior. Dimension: N - k = kn + s. Correct.

**Editorial (none affects correctness).** (i) Remove or correct the second remark of Section 8. (ii) S^f(2,2) > 3 is already explained in Klee's own paper (p. 263: the angles are bounded by dihedral angles), which also gives S^f(2,2) <= 36.

## 3. Removing the exceptional set (referee's addition; needs its own check)

Let s = 0, k >= 2, d = kn, D = 2(n-1). Then d - D >= 2.

**Charts.** By Lemma 3 there is a finite x in B. Use the block C with pivot x (or the dependent block). If cases 1-3 of Section 4 do not apply, case 4 gives alpha_x = 0, so type II_m with 2 <= m <= n. This is all that is needed; Lemma 4 and Section 6 are not used.

**Lemma F.** *There are, for m = 2..n, affine maps f_m from R^D onto the affine hull of the standard simplex Delta_m, and affine maps W_m: aff Delta_m -> R^D, with f_m W_m = id, with f_m(W_{m'}(Delta_{m'})) in the relative interior of Delta_m for m' != m, and with f_m(0) = barycentre.*

*Proof.* Let gamma(t) = (cos jt, sin jt), j = 1..n-1; the curve affinely spans R^D. Choose theta_2..theta_n so that the nodes t_{m,i} = theta_m + 2 pi i/m (i = 1..m) are distinct mod 2 pi for different m. Let
F_m(t) = (1/m^2) (sin(mt/2)/sin(t/2))^2 = (1/m) (1 + 2 sum_{j=1}^{m-1} (1-j/m) cos jt) (Fejer kernel). It is >= 0, F_m(0) = 1, and it vanishes exactly at the other multiples of 2 pi/m. The sum of F_m(t - t_{m,i}) over i is 1, since the frequencies 0 < j < m cancel.
As the degree is at most n-1, F_m(t - t_{m,i}) = f_{m,i}(gamma(t)) for a unique affine function f_{m,i} on R^D with constant term 1/m, and sum_i f_{m,i} = 1. Let W_m send vertex i to gamma(t_{m,i}).
Then f_{m,i}(gamma(t_{m,l})) = delta_{il}, and f_{m,i}(gamma(t_{m',l})) > 0 for m' != m. QED

**Gluing.** Write R^d = R^D + E_0 orthogonally, dim E_0 >= 2, and extend f_m to R^d by ignoring E_0. For type II_m let N_m = ker(linear part of f_m) + E_0, of dimension (D-m+1) + (d-D) = d-m+1; for type I let N_1 = R^d. Choose distinct unit vectors c_s in E_0.
Put Psi_s(delta, y) = W_m(delta) + g_s(y) on Delta_s x F_s (for type I: g_s), with g_s from Lemma 5 in N_m, for the vector c_s and the compact set L_s = {x in N_m: |x| <= R, c_s.x <= max_{t != s} c_s.c_t + eps}.
So Psi_s(P_{C_s}) contains {x : f_m(x) in Delta_m, x - W_m(f_m(x)) in L_s}, and block t lies in {W_{m'}(delta) + c_t + b : b in N_{m'}, |b| <= eps} (first term absent for type I). Take such an x with s != t.
* m' = m >= 2: the R^D-part of b lies in ker f_m, so f_m(x) = delta. For m' != m: f_m(x) = f_m(W_{m'}(delta)) + O(eps), or f_m(0) + O(eps) for type I, which is in Delta_m for small eps by Lemma F and compactness.
* y = x - W_m(f_m(x)) (y = x if s has type I) lies in N_m, is bounded by a constant R independent of eps < 1, and its E_0-component is that of c_t + b, so c_s.y <= c_s.c_t + eps.

Hence every block satisfies all inequalities of every chart, and the rest of the proof of Proposition 6 applies word for word. With Section 1 and the case s >= 1:

> **A^f(n,r) = xi^{a,f}(n,r) = ceil(n(r+1)/(n+1)) for all 2 <= n <= r.**

*Where to attack it:* the claim sum_i f_{m,i} = 1 as affine functions (it holds on gamma, which spans); m' = m with s != t; and that the pivot x of the last block has alpha_x = 0 in case 4, so m <= n.

## 4. Tests (exact rationals, own code; samples, not a proof)

The author's scripts: seven runs of `check_charts.py` (six from the table, and one extra, `2 2 0 300 5 x`) and both `check_gluing.py` runs. The table counts and stated outputs were reproduced and there were no failures.

Own scripts (python-flint; infinitesimals imitated by powers of 10^-40):

| Command | Result |
|---|---|
| `ref_charts.py 3 4000 2 gen`, `3 4000 2 bad` | N = 8: 0 failures; 172 type II_2, 59 uses of Section 6 |
| `ref_charts.py 4 1500 2 bad`, `4 800 2 gen` | 0 failures; types II_2 and II_3 occur; 11 uses of Section 6 |
| `ref_charts.py 5 800 2 bad`, `5 400 2 gen`, `5 300 3 bad` | n = 5, N = 12: 0 failures in 1500; Section 6 reached once |
| `ref_deep.py 4 3000 5 chain`, `6 60 5 chain`, `2/3/4 .. 1` | Lemma 4 with path length 2 checked about 900 times, Section 6 claim with length 2 checked 22 times, 0 failures. Length 3 did not occur |
| `ref_glue.py list` | n = 3, N = 8: 32 polytopes are proper sections of ONE explicit 6-polytope (32 blocks) |
| `ref_glue.py types n 1`, n = 4, 5, 6 | author's gluing with all product types m = 2..n-1 together, d = 8, 10, 12 (n = 6 is the tight case dim E_0 = 2): passes |
| `ref_fejer.py cert n`, n = 3, 5, 7, 9, 13, 16 | Lemma F with exact rational data near the Fejer configuration: passes |
| `ref_fejer.py glue n 1`, n = 2, 3, 4, 5 (and `3 2`) | the new gluing with all types m = 2..n, in dimension 2n: passes |

The list for n = 3 contains the regular and an irregular hexagonal prism, octahedron, truncated tetrahedron (also with truncations 10^-30 from disappearing, and 10^-30 from the octahedron), heptagonal pyramid, cubes with vertices or an edge cut at depth 1/2, 10^-9, 10^-30,
cubes, tetrahedra and bipyramids with nearly doubled facets (tilt 1/2, 10^-9, 10^-30), a gyrobifastigium type and six random ones. Each was checked to have exactly 8 facets. Chart weights stay <= 1 as the tilt goes to 0, as the compactness argument predicts.
A cube itself has 6 facets and is outside the statement.

## 5. Priority

* Klee 1960: introduction and the theorem part of Section 4 read. Only the bounds are proved; he says he does not know whether xi^{a,f}(2,5) is 4 or 5.
* Titles of all OpenAlex works citing Klee 1960 (88), Lindenstrauss 1966 (35) and Shephard 1964 (1): almost all on polyhedral Banach spaces; no title suggests a determination of xi^{a,f} or A^f.
* Shephard, *On a conjecture of Melzak* (publisher's page only): no polyhedron contains all triangles up to similarity. No overlap.
* zbMATH Open, Crossref, arXiv, Zenodo, web: nothing. Feldman, arXiv:2609.26129 (2026), "universal cross-sections", concerns limits of parallel sections (abstract read); no overlap.
* **Not reached:** the text of Lindenstrauss 1966, Davis 1953, Melzak 1959, and hexagonmath.org (a web search restricted to it returned no page from the site). Novelty stays provisional.

## 6. Not checked

A complete explicit chart family for any (n, N) (compactness gives no list); Lemma 4 by computer for paths of length >= 3; the similarity remarks of Section 9 beyond Klee's Theorem 4.4; the searches the author reports. Section 3 above has been tested by its own author only.
