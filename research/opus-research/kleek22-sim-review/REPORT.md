# Referee report: `kleek22-sim` (Klee's K22, similarity version)

*AI-generated referee report. Neither the proof nor this report has been peer reviewed by a human.*

Object: `research/opus-research/kleek22-sim/PROOF.md`, with STATUS.md and check_similar.py. N = r+1 throughout.

## Verdict

| Part | Verdict |
|---|---|
| Lower bound for polytopes, S^f(n,r) >= n+r-floor(r/(n+1)) (Section 1) | **correct** |
| Upper bound, n = 2, explicit polytope (Section 2) | **correct** |
| Upper bound, n >= 3, gluing (Sections 3-4) | **correct** |
| Bodies in the plane, xi^{s,f}(2,r) = ceil(2(r+2)/3) (Section 5) | **correct** |
| Side result, unit (m+n-1)-cube (Proposition 4) | **correct**, but the method is not new: credit Naumann 1956 (below) |

I found no gap. I rederived every step by hand and tried to break the result by computation. The only required changes are to attribution.

## Required changes

1. **Naumann must be cited for Proposition 4 and for the "extra factor R^{n-1}" idea.** PROOF.md says Naumann was not read. The volume is openly readable at the
   Göttingen digitisation centre (GDZ, PPN266833020_0065); I read all 13 pages.
   * Satz 5.2 is the theorem Klee quotes: every n-polytope with m facets is a section of a cube of dimension 2^n(n+1)m. Proposition 4 improves this to m+n-1.
   * Section 6 (Satz 6.3) already has the key step, for *centrally symmetric* polytopes: rotate to the principal axes of the inertia ellipsoid of the facet normals, then add redundant
     strips in n-1 axis directions so that the ellipsoid becomes a sphere. He gets dimension m + t(n-1), with t >= m(R/r)^2 depending on the roundness of the polytope. He remarks (p. 100) that
     general polytopes can be treated the same way and does not do it. The new points in Proposition 4 are scaling so that t = 1 suffices, and arbitrary polytopes.
   * The linear algebra (n-1 extra vectors complete any spanning family in R^n to a tight frame) is also a standard remark in frame theory.
   * Nothing in Naumann determines S^f, gives a lower bound, or uses relations between the coordinates. There is no conflict with Theorem 1 or 2.
2. Update Section 8 and STATUS.md ("Not read: Naumann") accordingly.

Optional: in Section 1 say that lambda_i > 0 because the flat meets int P. In Lemma 5 say that D_s means 2 when there is only one point.

## Statement and known values

Read: K22 with Grünbaum's comments (transcription), Klee 1960 (definitions, 3.5, 4.1-4.4 and the discussion on pp. 262-263), Shephard 1964, Melzak 1959, Naumann 1956.

* Klee's similarities need not preserve orientation. This makes no difference here: the constructions reach every polygon directly, and the lower bounds allow every isometric embedding.
* "Proper section", "r+1 maximal faces" (exactly N facets) and boundedness of P are used correctly.
* Consistency: Shephard S^f(2,2) > 3 (formula 4); Melzak xi^{s,f}(2,2) = 3 (formula 3); Klee xi^{s,f}(2,3) > 3 (formula 4); Klee's bound n(r+2)/(n+1) and the upper bound 2^n(n+1)(r+1) hold;
  for n = 2, S^f >= A^f = ceil(2N/3).
* The remark in Section 6 about Klee's Proposition 3.5 is right. Similarity classes of n-polytopes with r+1 facets have dimension n(r+1)-n(n+1)/2-1, not (r-n+1)n, unless n = 2. The true
  dimension is never smaller, so Klee's lower bound survives.

**Why polytopes need more than bodies.** The count 3d-2 >= 2N is the generic one. A polytope has finitely many facets, so very flat polygons must all be cut out by one fixed facet tuple. That forces those
facet hyperplanes to contain a common (n-1)-flat, and one works in a cone in R^{d-n+1}, which gives the smaller count (n+1)(d-n+1)-1 >= nN. A body escapes because
it can use infinitely many "facets", with corners that become flatter and flatter. So the gap between the two answers is genuine.

## Step by step

**Section 1.** Comparing coefficients in b-a.phi(w) = lambda_i(1-u_i.w): the y-part gives lambda_i <= mu eps/|u_i^y|; the x-part gives U^T a -> 0; the constant gives b-a.p = lambda_i -> 0, as mu is bounded
(P is bounded and n >= 2). The vectors a and numbers b come from a finite list and are constant on the subsequence, so the limits hold *exactly*: a is orthogonal to im U^0 and b = a.p^0.
Passage to (3): substitute b = a.p^0 for one fixed eps; no limit is involved. Then u is recovered from the linear map M: R^{n+1} -> W, dim W <= d-n+1, with lambda_i = -a.M(1,0) and
-lambda_i u_i given by the other columns, invariant under positive scaling. Finitely many semialgebraic images of dimension <= (n+1)(d-n+1)-1 cover an open subset of R^{nN}. The integer rounding is right.

**Section 2.** The polar points are in strictly convex position, so the relation among u_1, u_{3j-1}, u_{3j}, u_{3j+1} always has signs + - + -. The relations share only index 1, so they can be normalised together.
I - mu A^T A has rank <= 1. The inequalities z_i <= 1 and 0 <= t <= 1 are inactive because all coordinates are 1-Lipschitz and the diameter is < 1. So the section is exactly Q and is proper.
For N = 3 this is simply the 4-cube, and for N = 4 it is {z_1-z_2+z_3-z_4 = 0} in the 5-cube.

**Sections 3-4.** Lemma 5: the constants 1/8, 3/8 and |x-p_s| <= 3 are right, and b = 0 is allowed. Lemma 6 covers non-simple polytopes (zeros in the type), including the case c_1 = 0. dim L = N-k because each
relation is nonzero on its own block J_j. The stretch tau makes all facet normals of the cone nearly equal, uniformly, since there are finitely many types. Isometry is measured in the stretched norm of L_s, as it must be.
Every polytope with exactly N facets has a type in the finite list. The section is exact because K lies inside T_s(cone), and proper because Phi(0) is in int K_s.

**Section 5.** Lower bound: fine (direct proof given). Derivative (5) and its dual conditions (a)-(c): rederived. Dimension of the bad set: right.
R = 3: 2N-4 <= 3m. R = 1: at most a one-dimensional cone, from a pair of parallel sides. R = 2: the three positions of the line (at infinity, generic, a side line) are exhaustive.
In the generic case three distinct points of P^1 x P^1 on one projective line force a ruling, hence concurrent or parallel side lines, which is impossible; I checked the coincidences (sides parallel to the line, N = 3, N = 4).
The bound N-1 <= 2m holds for all N >= 3, with equality at N = 3 and 5. The dependence on T enters only through theta = 1/T^2 in [0,1], so the neighbourhoods are uniform in T by compactness, and the order of choices
(cover, then points p_s, then T_s) is legitimate. The infinite hull is bounded, closed and has interior, and Lemma 5 needs only D_s > 0 for each s, so K is a convex body of dimension m+2.

**Proposition 4.** Correct as stated, with the padding coordinates 1/2 for fewer facets.

## Computation (`referee_test.py`, own code; tests, not proofs)

Run with `python3 referee_test.py plane|lower3|lower4|body|glue|all` (numpy, scipy, mpmath).

| Test | Result |
|---|---|
| `plane`: section of the whole P_N recomputed from all its inequalities and compared with the target, 400 digits, N = 3..8, 61-69 polygons each (needles, obtuse and 10^-25-thin triangles, squares, thin parallelograms, trapezoids, near-triangles, squashed regular N-gons, clustered vertices) | every section has exactly N sides and is congruent to the target; relative error < 10^-320 |
| `lower4`: pentagon squashed by eps, three random 4-polytopes with 8 facets, similar copies on all ordered 5-tuples of facets found by solving the system numerically | true sections for eps = 1 (75, 62, 42) and 0.3 (28, 14, 25); for 0.1: 1, 0, 0; for eps <= 0.03 none, as Section 1 predicts |
| `lower3`: triangular sections of random bounded 3-polytopes (4, 5, 6, 8 facets) | largest angle found 161, 150, 147, 147 degrees, bounded away from 180 (heuristic search) |
| `body`: chart equation solved for perturbed polygons, N = 3..6, T = 1, 10^2, 10^4, 10^6 | always solved, with parameters of the same size for all T |
| `glue`: n = 3, N = 5, d = 6, all 25 sign types glued | 3125 linear programs: every block is inside every other cone (margin 0.41); 300 random polytopes, 78 of them with four coplanar polar points, have isometric copies in their chart |
| author's `check_similar.py 600 2` | reproduces the stated output exactly |

Two early runs of my own script reported failures. Both were bugs in my test (t was not centred on the polygon; unbounded "polytopes" were admitted in `lower3`), not in the proof.
The author's script is sound, but parts A and B check the identities rather than recomputing the section; `plane` fills that hole for n = 2.

## Priority

* No determination of S^f(n,r) or xi^{s,f}(2,r) was found beyond xi^{s,f}(2,2) = 3 (Melzak), xi^{s,f}(2,3) > 3 (Klee) and S^f(2,2) > 3 (Shephard).
* Searched: web, arXiv, zbMATH Open, Crossref, OpenAlex (also restricted to 2025-2026), hexagonmath.org ("Klee": 6 works, none relevant; five other queries: 0 works); the author's list of works citing Klee, Lindenstrauss, Shephard, Melzak and Naumann (titles, partly).
* **Overlap found:** Naumann 1956, Section 6, for the method of Proposition 4 (see above).
* **Not reached:** the text of Lindenstrauss, *Notes on Klee's paper* (Israel J. Math. 4 (1966) 235-242, paywall); Zenodo's own search (403; only an ordinary web search was made);
  Kawashima, *Polytopes which are orthogonal projections of regular simplexes* (Geom. Dedicata, 1991), which concerns the dual side and could overlap with Proposition 4 only.
  Theorems 1 and 2 should therefore be called "new as far as we could find".

## Not checked

The remark in Section 6 that (6) can fail for n >= 3; an exact (rather than floating-point) version of `glue`, `body`, `lower3` and `lower4`; the infinite gluing itself, by computer; a formal verification.
