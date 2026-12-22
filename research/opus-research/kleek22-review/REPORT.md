# Referee report: `kleek22` (Klee's K22, plane affine case)

*AI-generated referee report. Neither the proof nor this report has been peer reviewed by a human.*

Object: `research/opus-research/kleek22/PROOF.md`. Claim: A^f(2,N-1) = xi^{a,f}(2,N-1) = ceil(2N/3) for all N >= 3.

## Verdict

| Part | Verdict |
|---|---|
| Lower bound (Section 1) | correct |
| 3 not dividing N (Section 2) | correct |
| N = 6 (Section 3) | correct |
| N = 3k >= 9 (Sections 4-7) | correct; no gap found |

Only editorial fixes are needed (below). I rederived every step by hand and tried to break it by computation.
The priority statement stays provisional: Lindenstrauss 1966 was not readable.

## Editorial fixes

1. **Section 0, quotation.** The 2010 transcription prints "xi^{a,f}(n,r) **=** A^f(n,r) <= r", not "<=". PROOF.md silently writes "<=".
   "<=" is surely meant (two lines later Klee asks whether A^f(2,5) = xi^{a,f}(2,5)), but the correction should be stated.
   The next line of the transcription has another misprint, noted by Grünbaum ("r or 5" for "r or 4").
2. **Section 1, convex bodies.** The bound is only cited. The citation is right (I read Klee's Theorem 4.2 and its proof, Acta Math. 103, pp. 261-262; it covers
   arbitrary convex bodies and proper sections). A self-contained proof takes three lines: for a convex body K in R^d and affine phi with phi(0) in int K,
   the gauge of phi^{-1}(K) is locally Lipschitz in phi (3d parameters); on N-gons the vertex tuple is locally Lipschitz in the Hausdorff metric; Lipschitz maps
   do not raise Hausdorff dimension, and the convex N-gons with 0 in their interior
   already form a nonempty open set in R^{2N} (for these, a proper section has phi(0) in int K automatically); so 3d >= 2N. This is Klee's own method.
3. **Section 6.** Say explicitly that l_0 = j needs no sign condition because alpha_j/alpha_l is then infinitesimal for l != j.

## Step by step

**Statement.** "Proper" = the flat meets the relative interior; r+1 maximal faces = exactly N sides. Both are respected.
For N <= 5 the value is N-1, as Klee says; for N = 6 it is 4, which answers his "4 or 5" question. Everything lies between 2N/3 and N-1.

**Section 1.** For each target Q the map phi is chosen with phi^{-1}(P) = Q, so the 2N semialgebraic maps from R^{3d} cover an open subset of R^{2N}. The bound is 3d >= 2N, i.e. ceil(2N/3).

**Section 2.** (2) gives phi^{-1}(P) = Q exactly, so there are no extra facets, and phi(0) = lambda > 0 makes the section proper. Lemma 1 is right, including the four-point exception.
The polytope is one fixed labelled polytope; only the labelling of the polygon's sides varies. Dimension N-1-r is 2k+1 for N = 3k+1 and 2k+2 for N = 3k+2.

**Section 3.** Lemma 2: I rechecked the orders b_y < b_x, c_z < c_y, b_y < c_y, the partition of the half hexagon, and the interior cover of the cut. They use only convex position, so
thin hexagons, parallel sides and concurrent diagonals are included.

**Section 4.** Every convex N-gon has a normalised affine image (John). There are countably many charts because the data are rational. For a fixed chart "covers U" is a finite system of polynomial
equalities and strict inequalities in (lambda, U), so it passes from the ultrapower to almost all indices; no more of Los's theorem is used. The bound lambda_i < C is not needed for that transfer.
It is needed in Section 7, for the truncation. Proposition 4 needs 0 in int conv of the standard parts, which (3) gives.

**Section 5.** (A1), (A2)(i)-(iv) hold. Lemma 5: all three rows of the table are right, the separation theta(q_X2) < theta(q_X1) is strict, and only the weight of the side point is infinitesimal.
Lemma 6, Case I: if no robust structure exists, x, y, z have collinear positions; the distinct, two-equal and all-equal cases are all covered, as are coincidences with the positions of a, b, c.
Case II: exactly four positions; I checked each possible position of g and all three possible sets A(X). The last sub-case (pivot b, pair d,g, sides c and x, sixth point y) meets the hypotheses of Lemma 5.
(H3) holds in every case, and it is what makes (6) sufficient.

**Section 6.** At least five points outside F are available at each removal, so V has six points and contains F. Weights on T_j are at most the weight at w_j, so all quotients lambda_i/alpha_l are finite.
(5) follows by applying the dual basis. The choice of eta satisfies (4) and (6) together in every case, including i* = w and B_{i*} = 0. (C1)-(C3) hold; z^- is a nonnegative kernel vector with h(z^-) = -D.
*Sanity:* for N = 6 no triple is removed, h_0 >= 0, and (C2) fails, so the method says nothing there, as it should. The number of relations is fixed at k-1, so no dimension below 2k is ever produced.

**Section 7.** (8) is right. For s != t the bracket is positive on B(p_t, delta) independently of rho, so all blocks satisfy z_i >= 0 for every chart, hence so does their hull. The other blocks may meet the plane,
but only inside the target polygon, so they do no harm. The truncation z_i <= R does not cut phi(Q), since lambda_i(1-u_i.w) <= 3C < R. The dimension is 2k and phi(0) is interior.

## Computation (`referee_test.py`, exact rationals, own code)

Polygons are built from two chains with edge lengths and slope gaps at scales 1, eps, eps^2, eps^3, eps^5 (eps = 10^-12), with 0 at or near a crossing of diagonals, on a diagonal, or generic.
The script follows the proof (triple removal, Lemma 6 structure, the stated sign rule (6)); it does not search over eta. Command: `referee_test.py MODE COUNT SEED`.

| Test | Result |
|---|---|
| `hex4 2000 1` | every hexagon is a section of the 4-polytope |
| `lemma6 1500 2` | 0 failures; 202 cases have one infinitesimal weight |
| `chart9 1500 3` | 0 failures; weights <= 64.8, D >= 1/512; 181 cases with infinitesimal alpha |
| `chart12 400 4`, `chart15 200 5` | 0 failures; weights <= 417 and <= 12.7 |
| `chart9 1000 11`, eps = 10^-12 and 10^-30 (`EPSEXP`) | 0 failures; the same bounds 55.5 and 1/128 to the printed digits, as the compactness argument predicts (a run at 10^-60 hit the time limit, no result) |
| `glue 4 6`, `glue 5 8` | N = 9, four and five charts in R^6: every block lies in all half-spaces z_i >= 0 of all charts, and every target has exactly 9 sides (exact) |

A first run of `hex4` reported 7 uncovered hexagons out of 3000. That was a bug in my generator (0 was outside the hexagon in the three cases I inspected); with an exact interior test there are none.
The author's scripts reproduce their stated output exactly (0 failures in 3000; support function error 1.16e-09).
These are tests on samples, not a proof; "infinitesimal" is simulated by small rationals.

## Priority

* Klee 1960 (Theorem 4.2 and discussion read): lower bound, and "4 or 5" for N = 6 left open. No later determination found.
* Padrol-Pfeifle, arXiv:1404.2443 (abstract and opening of the introduction read; the rest only searched by keyword): sections of polytopes with few *vertices*, with the polytope depending on the polygon. No conflict, no overlap with K22.
* Titles of the works citing Klee 1960 and Lindenstrauss 1966 (OpenAlex), and searches of Zenodo, Crossref, zbMATH Open, arXiv and the web: nothing on the least dimension for polygons.
* hexagonmath.org: "Klee" gives 6 works, none on this topic; "Unsolved Problems in Intuitive Geometry", "convex polygon section", "universal polytope", "affinely equivalent section" give 0.
* **Not reached:** the text of Lindenstrauss, *Notes on Klee's paper* (Israel J. Math. 4 (1966) 235-242; paywall). It should be read before any novelty claim.
  Its published abstract speaks only of universal Banach spaces and infinite-dimensional conjugate spaces, which suggests no overlap. Davis 1953, Shephard 1964 and Melzak were not read.

## Not checked

The full Padrol-Pfeifle paper; the two earlier notes beyond their statements and first sections (their results are reproved in PROOF.md); a formal verification; an explicit complete set of charts for N = 9.
