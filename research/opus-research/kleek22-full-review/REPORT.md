# Referee report: Section 3 of `kleek22-high-review/REPORT.md` ("Removing the exceptional set")

*AI-generated referee report. Neither the argument nor this report has been peer reviewed by a human.*

Read: `kleek22-high/PROOF.md` (sha1 b31771da...), `kleek22-high-review/REPORT.md` (sha1 50264610...). Notation as there: N = r+1 = k(n+1)+s, 0 <= s <= n, d = N-k = kn+s = ceil(nN/(n+1)).

## 1. Verdict

| Part | Verdict |
|---|---|
| Lemma F (Fejer placement), n >= 2, including m = n and n = 2 | **correct** |
| Lemma 3 + case 4 (type I or II_m, 2 <= m <= n, for every U) | **correct** |
| Gluing inequalities | **correct**; three things left implicit there are written out in Section 4 |
| Coverage of all 2 <= n <= r | **correct**; Section 3 covers *every* case s = 0, k >= 2, which contains the exceptional set |
| Section 3 as a whole | **correct, no gap found.** The edits of Section 6 only write out what "applies word for word" means |

**Final statement.** For all integers 2 <= n <= r: A^f(n,r) = xi^{a,f}(n,r) = ceil(n(r+1)/(n+1)).
(Affine version of K22, polytopes with exactly r+1 facets, proper sections. Nothing is said about the similarity version.)

## 2. Charts: what Section 3 uses

Rederived: chart definition, (1), Corollary 2, removal step, extension property (4), criterion, rank, cases 1-4, Lemma 3.

* **Lemma 3.** The field K is only totally ordered with infinitesimals, but there are finitely many partitions, so a maximal |det C| exists. In a shortest cycle with infinite B-vertices a chord y_j -> x_m (m != j+1) or x_j -> y_m (m != j) closes a strictly shorter cycle among
  the same vertices. So kappa-bar[I,J] and beta*[J,I] are monomial matrices, det kappa[I,J] is a unit and |det beta[J,I]| = prod ||x_j|| * unit is infinite. The exchanged B' is again a bar-basis and |det C'| > |det C|: contradiction. This includes l = 1.
  Every vertex has an out-arc, so if all of B were infinite there would be such a cycle. Hence a finite x in B exists for **every** U satisfying (2) over K. Nothing about simplicity, distinct standard parts or general position is used. If some admissible C is K-dependent, Lemma 3 is not needed: C is a block without pivot, and case 1 or 2 gives type I.
* **Case 4 gives alpha_x = 0.** x is the pivot of the last block and lies in B. If alpha_x < 0, case 1 applies; if alpha_x > 0 (also infinitesimal), case 3 applies to that block. So in case 4 alpha_x = 0 exactly, M_+ is contained in B \ x, m <= n; m >= 2 by convex position. Pivots of the earlier blocks may lie in B, in C or in later blocks; case 4 says that none lies in M_+, so all relation rows vanish on M_+. Correct.
* **Product structure.** P_C = Delta_m x E, E = {z >= 0 : rho^j z = 0} in N-m coordinates. The k-1 relation rows are independent and vanish on M_+, and E contains a strictly positive point, so dim E = N-m-(k-1) = d-m+1. E is a cone, so its recession cone is full-dimensional, as Lemma 5 needs.
* **m = 1** does not occur as a product type (e = b-hat would mean b = 0). Type I plays that role, with N_1 = R^d and no simplex.
* **Simplification.** Only (5)'s consequence "W contains a bar-basis" is used now. So the Steinitz set W_0 can be replaced by any bar-basis: then |R \ G| >= 2n+2 before each removal.
* **Corollary 2** has the same proof with the type list "I, II_m with 2 <= m <= n": the pairs (rational chart, integer bound) are still countable, "covers with weights <= c" is still one first-order formula, and only finitely many charts result. Charts that cover no U are dropped.

## 3. Lemma F

* F_m(t) = |1+z+...+z^{m-1}|^2/m^2 with z = e^{it}, so F_m >= 0, F_m(0) = 1, zeros exactly at the nonzero multiples of 2 pi/m, and F_m = (1/m)(1 + 2 sum_{0<j<m} (1-j/m) cos jt).
* cos j(t-a) = cos ja cos jt + sin ja sin jt with 1 <= j <= m-1 <= n-1: F_m(t - t_{m,i}) is an affine function f_{m,i} of gamma(t) in R^{2(n-1)}, constant term 1/m. **m = n is allowed** (degree n-1 is the top frequency of gamma).
* sum_i f_{m,i} = 1 **as affine functions on R^D**: the constants add to 1, and the coefficient vectors cancel because sum_i e^{ij t_{m,i}} = 0 for 0 < j < m. (Also: 1, cos jt, sin jt are linearly independent, so gamma affinely spans R^D and an affine function is determined by its values on the curve.)
* f_{m,i}(gamma(t_{m,l})) = F_m(2 pi (l-i)/m) = delta_{il}. So f_m W_m = id on aff Delta_m, W_m is injective, the linear part of f_m has rank m-1, and its kernel has dimension D-m+1.
* f_{m,i} vanishes on the curve only at nodes of the m-system. For m' != m the nodes are different, so f_{m,i} > 0 at every vertex of W_{m'}(Delta_{m'}); by convexity f_m maps the whole simplex into relint Delta_m. Nodes can be made distinct: finitely many differences theta_m - theta_{m'} are forbidden.
* f_m(0) = (1/m,...,1/m).
* n = 2: D = 2, only m = 2, two antipodal points of the circle, f = (1 +- cos(t-theta))/2. Correct.

## 4. Gluing

**Order of choices** (implicit in Section 3; this is what avoids circularity): the finite chart list; theta_m, W_m, f_m; the c_s; then R; then eps; then L_s; then g_s. R = 2 sqrt(n-1) + 2 works, since |W_m(delta)| <= sqrt(n-1) (|gamma|^2 = n-1), |c_t| = 1, |b| <= eps < 1.
eps must satisfy (i) eps < 1 - c_s.c_t for all s != t, and (ii) f_m(p)+l_m(b) in Delta_m for |b| <= eps and p in the compact set {0} union all W_{m'}(Delta_{m'}), m' != m, where l_m is the linear part of f_m. Both are finitely many conditions. **Section 3 states (ii) but not (i)**; (i) is needed so that L_s lies in {c_s.x < 1}, as Lemma 5 requires. It is in the old proof, so this is an omission of wording only.

**Psi_s is an affine isomorphism onto R^d.** Domain dimension (m-1)+(d-m+1) = d. Its inverse is x -> (f_m(x), g_s^{-1}(x - W_m f_m(x))); here l_m(x - W_m f_m(x)) = f_m(x) - f_m W_m f_m(x) = 0, so the second argument lies in N_m. The sum aff W_m(Delta_m) + N_m need not be orthogonal; the old proof used orthogonality only for the norm bound and for c_s, and both are replaced below.
dim N_m = (D-m+1)+(d-D) = d-m+1 = dim F_s, and c_s in E_0, E_0 contained in N_m. So Lemma 5 applies.

**Block t against chart s, s != t.** x = W_{m'}(delta) + c_t + b (no W-term for type I), b in N_{m'}, |b| <= eps; write b = b_D + b_E.

| type of s | type of t | simplex inequalities of s |
|---|---|---|
| I | any | none |
| II_m | II_m | l_m(b_D) = 0, so f_m(x) = delta in Delta_m **exactly**; this may be tight, there is no eps-room and none is needed |
| II_m | II_{m'}, m' != m | f_m(x) = f_m(W_{m'}(delta)) + l_m(b_D), in Delta_m by (ii) |
| II_m | I | f_m(x) = f_m(0) + l_m(b_D), in Delta_m by (ii) |

Cone part: y = x - W_m f_m(x) (y = x for type I) is in N_m, |y| <= R, and because W-terms lie in R^D and c_s in E_0, c_s.y = c_s.c_t + c_s.b_E <= c_s.c_t + eps. So y is in L_s, contained in g_s(F_s). Hence x is in Psi_s(P_{C_s}). Correct.

**The c_s.** Distinct unit vectors have c_s.c_t < 1 (equality in Cauchy-Schwarz forces c_s = c_t). A Euclidean space of dimension >= 2 has infinitely many unit vectors, dimension 1 only two, dimension 0 none. This is the only use of d-D >= 2. Since d-D = kn-2(n-1) = (k-2)n+2, it holds for **every** k >= 2 and n >= 2, with equality exactly for k = 2. The values 0 and 1 never occur.

**What the rest of the proof of Proposition 6 uses, checked for the new maps.**
1. P_s^0 = Delta_m x F_s^0 with F_s^0 compact (the bound c' > 1 does not cut the simplex): unchanged.
2. Psi_t(P_t^0) in Psi_s(P_{C_s}) for all s, t: shown above; s = t trivial. Hence P = conv of the finitely many blocks, a polytope, lies in every Psi_s(P_{C_s}).
3. For U covered by chart s: phi(Q) in P_s^0, since lambda_i(1-u_i.w) <= (n+1)c < c'; and Phi(w) in P implies phi(w) in P_{C_s}, that is w in Q. This needs only 2 and injectivity of Psi_s.
4. Phi is injective, as the u_i-hat span and Psi_s is bijective.
5. Phi(0) = Psi_s(lambda), 0 < lambda_i < c', is interior to the d-dimensional block Psi_s(P_s^0), hence to P. So dim P = d exactly and the section is proper.
6. At least two charts (repeat one if necessary).

Nothing else from the old gluing is used; orthogonality of the V_m and inequality (9) are not.

## 5. Coverage

r+1 = N >= n+1 gives k >= 1. The cases are exhaustive:

| case | upper bound d = kn+s from |
|---|---|
| s >= 1, k >= 1 | only type I; D can be taken 0, d >= n+1 >= 3 (old proof, Section 4 "Case s >= 1") |
| s = 0, k = 1 | N = n+1: all simplices are affinely equivalent, value n |
| s = 0, k >= 2 | Section 3, for every n >= 2 |

The exceptional set of `kleek22-high` (s = 0, 2 <= k < (n-2)/2) is strictly inside the last row, so Section 3 replaces the old gluing in all cases and part (b) of the old theorem is superseded.

*Lower bound.* For polytopes, Section 1 of PROOF.md is correct. For convex bodies Klee's theorem is cited; I did not read it, but a direct argument confirms it. If phi(0) is in int K, then phi -> phi^{-1}(K) is locally Lipschitz in the Hausdorff metric on the bounded sections
(gauge functions), so its image has Hausdorff dimension <= (n+1)d. On the open set of U in convex position, U -> conv U is locally bi-Lipschitz (compare support functions in the open normal cone of each vertex), and polarity is locally bi-Lipschitz, so the n-polytopes with N facets have dimension nN. Hence (n+1)d >= nN.

## 6. Minimal edits to `kleek22-high/PROOF.md`

1. Theorem: replace (a), (b), (E) by the final statement above; verdict "affine case solved"; drop "(E)" from "Not claimed" and the last sentence of "Relation to the plane case".
2. Proposition 1 and Corollary 2: "type II_m with 2 <= m <= n" instead of n-1.
3. End of Section 4: Steinitz's W_0 may be replaced by a bar-basis; the interior condition in (5) is then not needed.
4. Section 5: keep the setup and Lemma 3 (first statement). **Delete Lemma 4 and Section 6**; keep only the sentence "Use C with a finite pivot x; if cases 1-3 do not apply, case 4 gives alpha_x = 0, so 2 <= m <= n".
5. Section 7: keep Lemma 5. Insert Lemma F. In Proposition 6 replace (9) by "s = 0, k >= 2, or only type I occurs", replace V_m, sigma_m, V_m^perp by W_m, f_m, N_m, and state the order of choices and the two conditions on eps of Section 4 above. Delete (10) and the proof of (b).
6. Section 8: delete Claim G as an open point and the wrong second remark. Update Section 10 (items 1-3), and the remarks after the review.

## 7. Exact tests (samples, not part of the proof)

Own code, written from the text; no code shared with the author's or the first referee's scripts. Arithmetic over Q (python-flint). Floats only propose data (node positions, LP multipliers), and every asserted fact is checked over Q. Requires numpy and scipy.

`full_glue.py n k copies nI seed`: rational W_m, f_m near the Fejer data for all m = 2..n at once, corrected so that f_m W_m = id and sum f_{m,i} = 1 hold exactly; `copies` targets for each type II_m and nI for type I, each an n-polytope given by N points on the unit sphere (so exactly N facets).
It uses the full blocks P_s^0, not only the target sections. It checks every inequality of every chart on every other block by an exact weak-duality bound, then that each target is a proper section.

| command | N, d, dim E_0 | blocks | cross inequalities | result |
|---|---|---|---|---|
| `full_glue.py 2 2 3 3 5` | 6, 4, 2 | 6 | 180 | pass |
| `full_glue.py 3 2 3 3 5` | 8, 6, 2 | 9 | 576 | pass |
| `full_glue.py 3 3 2 2 1` | 12, 9, 5 | 6 | 360 | pass |
| `full_glue.py 4 2 2 2 1` | 10, 8, 2 | 8 | 560 | pass |
| `full_glue.py 5 2 2 2 1` | 12, 10, 2 | 10 | 1080 | pass |
| `full_glue.py 6 2 1 2 1` | 14, 12, 2 | 7 | 588 | pass |
| **`full_glue.py 7 2 1 2 1`** | **16, 14, 2** | 8 (II_2..II_7, I, I) | 896 | **pass** |
| **`full_glue.py 7 2 2 3 2`**, and seed 3 | **16, 14, 2** | 15 (each II_m twice, 3 of type I) | 3360 | **pass**, 54 simplex inequalities exactly tight (equal types, as predicted) |
| `full_glue.py 8 2 1 2 1` | 18, 16, 2 | 9 | 1296 | pass (exceptional case) |
| `full_glue.py 9 3 1 2 1` | 30, 27, 11 | 10 | 2700 | pass (exceptional case, k = 3) |
| `full_glue.py 4 2 2 2 1 3` | negative control, eps = 3 | 8 | | reports FAIL, as it should |

Last output line for `7 2 2 3 2`: `all 15 targets (7-polytopes with exactly 16 facets) are proper sections of the one 14-polytope  OK`. In these targets type II_m was forced by choosing a pivot with alpha_x = 0; for a generic target type I would do.

`check_pivot.py n k count seed`: degenerate configurations with t = 10^-60 imitating an infinitesimal (coincident standard parts, clusters at scales t and t^2, antipodal pairs). It checks that the maximal partition has a finite pivot, and that **every** finite pivot gives type I or II_m, 2 <= m <= n, with (1) exact, weights finite and positive, and the vector z^- for type I; Lemma 4 and Section 6 are not used, and G is a bar-basis rather than the Steinitz set.

| arguments | configurations | charts (one per finite pivot) of type I / II_2 | unique finite pivot |
|---|---|---|---|
| `2 2 1000 1` | 1000 | 2595 / 180 | 98 |
| `3 2 1000 1` | 1000 | 2649 / 283 | 59 |
| `3 3 300 2` | 300 | 1025 / 21 | 15 |
| `4 2 300 1` | 300 | 878 / 121 | 10 |
| `4 3 100 5` | 100 | 415 / 31 | 4 |
| `5 2 60 1` | 60 | 204 / 31 | 0 |
| `6 2 25 1` | 25 | 91 / 26 | 1 |
| `7 2 12 1` | 12 | 45 / 2 | 0 |

No failure in 2797 configurations.

## 8. Not checked

* The tests cover only finitely many charts; an explicit complete chart family for any (n, N) is still not known (compactness gives none).
* In `check_pivot.py` only product type II_2 occurred; forced large m is tested in `full_glue.py` only.
* Lemma 4 and Section 6 of the old proof (no longer needed); Klee's paper; priority and literature (no new search was made); the similarity version.
