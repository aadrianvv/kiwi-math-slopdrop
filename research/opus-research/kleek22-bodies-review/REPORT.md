# Referee report: `kleek22-bodies` (Klee's K22, convex bodies, n = 3)

*AI-generated referee report. Neither the proof nor this report has been peer reviewed by a human.*

Object: `research/opus-research/kleek22-bodies/PROOF.md`, with STATUS.md and check_bodies.py. N = r+1 throughout.

## Verdict

| Part | Verdict |
|---|---|
| Theorem 2 (lower bound, all n >= 2, and xi > beta at r = n(n+1)/2 - 2 for n >= 3) | **correct** |
| xi^{s,f}(3,3) = 5 | **correct** |
| Theorem 1, general r | **correct** |
| xi^{s,f}(3,4) = 6 | **correct** |

No gap was found. I rederived the lower bound before reading it, checked every step of the upper bound by hand, and ran independent tests. No mathematical change is required. The points below concern wording and attribution.

## Points to correct or add

1. **Do not say that Klee listed xi^{s,f}(3,3) as {5,6}.** PROOF.md does not say so, but the referee's assignment did, and the phrase could reach a summary. In K22 the values Klee calls unknown are xi^{s,f}(2,3), S^f(2,2), S^v(3,3)
   (and A^v(3,4), and A^f(2,5) in the affine case). His general bound n(r+2)/(n+1) <= xi^{s,f}(n,r) <= 2^n(n+1)(r+1) gives only 4 <= xi^{s,f}(3,3) <= 128. The interval {5,6} is from this repository
   (kleek22-sim, Section 6). The new value is an instance of Klee's general question ("determine xi^{s,f}(n,r)"), not one of the instances he singles out. The one he does single out for tetrahedra, S^v(3,3), concerns polytopes (6 in kleek22-sim).
2. "It was expected to be the exact value" (Section 0): say by whom. I found this expectation neither in Klee nor in the part of kleek22-sim that states the bound.
3. Section 2 uses "proper" essentially, and one sentence should say so. A flat in a supporting hyperplane is not covered, and for d - n >= 2 a body can have uncountably many n-dimensional boundary sections. Klee's Acta paper discusses this
   issue; his K22 asks for proper sections, so the theorem answers the stated question.
4. Section 4, "In the case eps_o = -1 change the signs" is redundant, since c_o = 1 already gives eps_o = +1. Lemma 5 is stated for N >= 7 but used only for N >= 9. Both are harmless.
5. Related recent work that could be cited: D. V. Feldman, *Qualitative convexity and universal cross-sections*, arXiv:2609.26129 (2026). It treats hyperplane sections up to translation and scaling near a boundary point, with *approximate* universality. No overlap with these theorems; it does not cite Klee.

## Definitions and known values

Read: K22 with Grünbaum's comments, and Klee 1960, introduction, 3.5 and Section 4 (local copies fetched by earlier agents).
"Proper" (the flat meets the relative interior), "r+1 maximal faces" (exactly N facets) and "convex body, not necessarily polyhedral" are used as in the source. Klee's similarities may reverse orientation; the lower bound allows all isometric embeddings and the upper
bound does not need reflections, so nothing changes. The formula agrees with Klee's bounds and with S^f from kleek22-sim (xi <= S^f for all r <= 12, equality at r = 4). beta is stated correctly: D(d) >= nN iff d >= (nN-1)/(n+1) + n/2, and for n = 3 it is ceil((3r+8)/4).

## Theorem 2

* **What is counted.** Pairs (flat, similar parametrisation) are the maps w -> p + mu V w, a manifold of dimension d + 1 + nd - n(n+1)/2 = D(d). They are compared with polytopes in R^n, *not* modulo similarity, dimension nN. Nothing is quotiented on either side, so the count is consistent.
* **Where differentiability is used.** Psi consists of the gauges of phi^{-1}(K) in nN fixed directions. It is defined and locally Lipschitz on the whole open set where phi(0) is in int K, whether or not the section is a polytope or has N facets. So Rademacher applies on an open set, and there is no question about
  sections that are not N-faceted. The set Phi of relevant flats may be null or non-measurable; only the image matters.
* **Non-smooth bodies cannot evade it.** Second derivation, independent of the author's comparison functions: move phi_0 by the dilation about the common point (or by the translation) in both time directions. The section always stays inside the polytope cut out by the N fixed supporting half-spaces, which is phi_0^{-1}(K). So
  every gauge component has a minimum at t = 0 along this two-sided curve. If Psi is differentiable at phi_0, its derivative in this direction is 0. At corners Psi may fail to be differentiable, but those phi form a null set, and a Lipschitz map between equal dimensions has a null image on it. Flat pieces and corners need no special treatment.
* The velocity is a nonzero tangent vector of the manifold in both cases. N <= d is used only for "dependent linear forms in number <= d do not span".
* **Area formula:** correct for a locally Lipschitz map between manifolds of the same dimension. The contradiction is with an open set of polytopes, so universality is used only near one polytope.
* **Arithmetic.** For N = d = n(n+1)/2 - 1: D(d) = nd = nN, D(d-1) < nN, and N >= n+1 iff n >= 3. For n = 3, d = 5 is the only case with N >= 4, N <= d and D(d) = 3N, so (3,4) is the only exception for n = 3.

## Theorem 1, upper bound

* **Lemma 3.** Correct for every configuration, including arbitrary positive weights and arbitrary partitions into at least 6 blocks. The identity "sum x_r E_r constant iff x in X(S), constant = tr C_x" is right (it uses M = I).
  Rank 3: c independent conditions, dimension 5 - c < R - c. Rank 2, case (i): c <= 1 + h(w); h = 2 forces [w] onto the common zeros of a pencil of conics, dimension <= 2 against R - c >= 3; h <= 1 gives 3 against 4.
  Parallelepipeds (p = 3): N = R = 6, c = 3, dimension 2 against 3. Case (ii): dimension <= 1 against 2. The margin is exactly 1 in each critical case, and the inequalities are strict.
  For k >= 1 the number of blocks can be exactly 6 (N = 9, 13, ...), where the lemma is used with no slack. That is consistent with D(d) = 3N there.
* **Lemma 4.** Correct. The choice M = I - nu nu^T/2 with b^0 = nu/sqrt 2 supplies the three forms divisible by nu.y; the four (or five) q_i need only span on the plane.
* **Lemma 5.** Correct; all three cases and the exchange step were checked, including the sub-case eta = 0 and the independence of the four points used.
* **Lemma 6 and (3), (4).** Correct. The kernel of tau has a positive vector for an open nonempty set of t, and generic t satisfy Lemma 3 or 4, so both can be had. The derivative of the conformality equation does not depend on theta because pi A_0 = 0. The implicit function theorem is therefore uniform on [0,1], including theta = 0, and W and R do not depend on theta.
* **Coverage.** Every u in U lies in one of finitely many strata: H by Lemma 5, circuits I_j because five vectors in R^4 are dependent. Coefficients are continuous on each stratum. Non-simple polytopes, parallel facets and coplanar polar points are included. No uniformity across strata or near degenerations is needed,
  because each u has its own neighbourhood in its own stratum and countably many suffice (Lindelöf). N = 4, 5 (extra dimension), 6-8 (k = 0) and >= 9 are all treated; the dimension N - k + eps equals ceil((3N+5)/4) except at N = 5.
* **Gluing.** The order is right: first W_s and R_s, then the points p_s, then theta_s, then rho_s. Lemma 7's constants are right (3/8 D^2 on both sides, |x - p_s| <= 3), and b >= 0 holds because the base point is interior. Since T_s(K_s) is in K, K is in T_s(Pi_s), and the section lies in the ball used to truncate, it is not altered.
  It is proper because phi(0) is interior to K_s. K is compact with interior points in R^d.

## Computation

`check_bodies.py all`: runs in 23 s and reproduces the stated output with no failures. It tests ranks, the block construction and the chart equation. It does not recompute a section from a body, and does not test the gluing. My script fills that hole.

`referee_test.py lemma3|rank|glue|all` (own code; numpy, scipy, python-flint; under a minute). These are tests, not proofs.

| Test | Result |
|---|---|
| `lemma3` (exact) | 35 configurations: cube, boxes, skew parallelepiped, prisms and skew prisms (up to 18 facets), pyramids, up to 9 pairs of parallel facets, antiprism, octahedron, 14-facet, rhombic dodecahedron, moment-curve type, all normals in two planes. For each, 40 choices of weights and partitions into exactly 6 blocks, several chosen to be unfavourable; random rational t. All 1400 ranks are 6 |
| `rank` (exact), tetrahedra | six shapes (regular, corner, sliver, needle, cap, one tiny facet): rank 12 of 12 in d = 5, with 15 parameters; rank 10 in d = 4 |
| `rank` (exact), N = 5 | d = 5: rank 14 of 15 for prism, pyramid and generic, as Theorem 2 predicts; d = 6: 15 |
| `rank` (exact), N = 6-12 | full rank 3N in dimension ceil((3N+5)/4) for every configuration tried, including N = 9, d = 8, where the matrix is square (27 x 27) |
| `glue`, tetrahedra in d = 5 (floating point) | 6 base tetrahedra of different shapes, each with a chart in R^5, glued as in Lemma 7. K is the hull of 360 points. For 90 target tetrahedra (independent perturbations of size 0.05 in all 12 coordinates) the section of K was recomputed **from K alone** by 900 linear programs: relative error 7e-11, deviation from similarity 3e-15. Every other chart lies inside each cone with margin 0.68 |
| `glue`, (N,d) = (5,6), (6,6), (9,8) | 32, 32, 16 targets, 4 charts each: section errors at most 7e-10, all targets reached |

The tetrahedron run is the local piece asked for: near each base tetrahedron a 12-parameter family of sections of one 5-dimensional polytope. It samples a neighbourhood and does not prove a covering. The covering follows from the exact rank 12 and the implicit function theorem.

An earlier run of my script reported one infinite and one 1e-5 error (N = 6 and N = 9). Both came from badly scaled linear programs. They disappeared after column scaling and tighter tolerances, and the inclusions behind them were then checked directly.

## Priority

Searched: OpenAlex (titles of the works citing Klee 1960, 88 records; Lindenstrauss 1966, 35; Naumann 1956, 12; Melzak 1959, 3; Shephard 1964, 1; and three text queries), zbMATH Open, arXiv, and general web search, including one restricted to hexagonmath.org, zenodo.org and arxiv.org.
Nothing determines xi^{s,f}(3,3) or any xi^{s,f}(n,r) with n >= 3. The citing works are almost all about polyhedral Banach spaces.
Not reached: the text of Lindenstrauss, *Notes on Klee's paper* (Israel J. Math. 4 (1966) 235-242). It should be read before novelty is claimed. Crossref and the works of Bezdek were not searched separately. "New as far as we could find" is the right wording.

## Not checked

The infinite gluing by computer; the test `glue` on polytopes in the lower-dimensional strata with N >= 9 (only the author's part C does this, in floating point; `rank` covers them to first order); a formal verification.
kleek22-sim was relied on only for S^f(3,r) in the comparison table; its Lemma 5 is reproved in PROOF.md and was checked here. In Section 7 (remarks, not claimed as proved) I checked the group count N >= f(f+1)/2, the examples (n,N,d) = (4,5,6/7) and (6,8-9,10-11), the parameter count for N >= sigma+n, and the example polygon x tetrahedron: all right.
