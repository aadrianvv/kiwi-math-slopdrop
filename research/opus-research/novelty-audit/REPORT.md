# Novelty audit of research/opus-research (22 December 2026)

*AI-generated literature report, not reviewed by a human. It says what was searched and found. "NEW as far as found" is not a proof of novelty. The correctness of earlier sources was not judged.*

## Most important findings

| Result | Verdict | Earlier source |
|---|---|---|
| thomas2 | **PARTLY ANTICIPATED** (free amalgamation, finite language) | Pongrácz, hexagonmath.org/2611.00356v1, Nov 2026 |
| hutchmunch2 | **LARGELY ANTICIPATED** (average vertex, better constant) | Kripner–Rozhoň–Šámal–Šindelář–Zámečník, hexagonmath.org/2611.00052v1, 4 Nov 2026 |
| meyer | **PARTLY ANTICIPATED** (lower bound up to √log, only n = 2p) | Z. He, Zenodo 24801229, 3 Dec 2026, record since deleted |
| pureo | **ANTICIPATED** (simple matroids), earlier than the source we credit | Y. Liu, Zenodo 23569812, 22 Oct 2026; Pullagurla, Zenodo 24908685, 6 Dec 2026 |
| riesz | **PARTLY ANTICIPATED** (necessity; a 4-dimensional example) | S. Chen, hexagonmath.org/2612.04016v1, 18 Dec 2026 |
| hurwitz | NEW as far as found, with close neighbours | Abdelli, Zuo, Podoliako (Zenodo) |
| thomas, tsuchiya, universalbp, ellipse6, driftpoints, sylvester, sylvester-uncond, slicing3d, gaussradon, kahnsaks, races, ryz15 | NEW as far as found | none |

**Main gaps.**
1. The README of arowana92/321-avoiding-superpatterns was NOT read, so whether it contains or implies our bound is undecided (section 4).
2. Lachlan's survey was NOT read (section 1).
3. The printed AIM wording of Meyer's problem was NOT recovered; in particular **the denominator is not confirmed** (section 3).

## Venues

**Searched**
* Hexagon: the complete public catalogue through its API (7,996 works, 1 Sep to 22 Dec 2026), pattern matching on titles, abstracts and tags. Full texts were not searched, only a few PDFs were read.
* Zenodo search API, records from June 2025 on. **Deleted records do not appear there**, so many topics were repeated on OpenAlex, which keeps abstracts of deleted Zenodo records. The meyer finding came only from OpenAlex.
* arXiv API by keyword; OpenAlex lists of citing papers; general web search.
* The OpenAI preprint catalogue (sites.pitt.edu/~hajlasz/OpenAI_Math_Catalogue.html): keyword match for the topics below. The only relevant entry is the general (non-symmetric) simplex theorem for isotropic constants, 5 Oct 2026, already cited in sylvester.
* MathOverflow, only through web search and one direct API request (question 155728).

**Not reachable**
* web.archive.org (connection reset); all 2013 AIM PDFs and pages (404)
* github.com/arowana92/321-avoiding-superpatterns (404 when fetched; a request to attach the repository was denied, and no other route was tried)
* Google Scholar (not searched directly), Semantic Scholar and Crossref (rate limits), ScienceDirect, core.ac.uk and one AMS PDF (403)

---

## 1. thomas: NEW as far as found

* **Still treated as open** by: Bodirsky–Bodor, arXiv:1810.05657, section 10 (source of both questions); Oberwolfach Report 58/2025; Cameron's survey arXiv:2602.22181 (Feb 2026), Question 8.1: "Decide Thomas' conjecture". Bodirsky–Bodor–Marimon, arXiv:2512.21278, cites Lachlan's survey. arXiv:2507.16985, Theorem 9.11, covers only a special class.
* **Bodor's thesis** (tud.qucosa.de, 77437): text search. It does not contain the result. Nearest is Theorem 4.4.8: "Every ω-categorical monadically stable structure has finitely many reduct up to interdefinability."
* **Lachlan's survey** (doi 10.1007/978-94-015-8923-9_6, 1997): NOT read (closed access). None of its 29 citing papers on OpenAlex has a title on this question. This is indirect evidence only.
* **Cherlin–Lachlan 1986**, cited by Thomas 1991: Junker–Ziegler say it is for "an example due to Cherlin and Lachlan of a structure having quantifier elimination in a finite relational language and a reduct of this structure that does not". Neither Thomas 1991 nor Cherlin–Lachlan was read in full.
* **Possible confusion:** P. Simon, arXiv:1807.07102, p. 88, says "the conjecture is known to be true" in the stable case. This is Simon's own Conjecture 8.1, not Thomas's.
* **Not an anticipation:** Pongrácz, hexagonmath.org/2611.00444 (15 Nov 2026), refutes only the existential strengthening of Thomas's conjecture.
* Queries: reducts / interdefinability / stable / finitely homogeneous / Thomas conjecture / Lachlan, on all venues.

## 2. tsuchiya: NEW as far as found

* Nothing on Hexagon, Zenodo (34 Ehrhart records scanned), arXiv, OpenAlex or the web. The only citing work on OpenAlex is a 2017 survey (doi 10.1007/978-3-319-51951-7_8). The source itself reports a check for d ≤ 1000.
* Seen by title only: Zenodo 24699885 ("matrix Hibi inequality") and 25038537 (Z. He, 10 Dec 2026, "An Ehrhart coefficient bound for lattice four-polytopes with twenty-nine lattice points").

## 3. meyer: PARTLY ANTICIPATED; the order √n is new as far as found

**Earlier result.** Zixuan He, *Convex bodies with identity covariance and large relative hyperplane projections*, Zenodo, doi 10.5281/zenodo.24801229, 3 Dec 2026. The record was removed on 18 Dec 2026 (Zenodo's tombstone: reason "spam", note "User was blocked"). The PDF could not be read; the text below is the abstract kept by OpenAlex (doi 10.5281/zenodo.24801228):

> "For each odd prime p, in real dimension d=2p there is an origin-symmetric polytope K_0 whose uniform probability measure has covariance exactly I_d and for which R_{K_0}(θ) ≥ c√(d/log d) for every θ∈S^{d−1}, with a single absolute constant c>0." Here R_L(θ) = |P_{θ^⊥}L| / |L|. "In every dimension d≥2, each convex body L with zero barycenter and uniform volume covariance I_d has a direction with R_L(θ) ≤ √d/2."

* **Relation to ours (my inference).** At identity covariance every central section of a symmetric body has volume at most C|K|, and |P_{v,u^⊥}K| = |P_{v^⊥}K|/|u·v| ≥ |P_{v^⊥}K|. So the abstract gives M_d ≥ c√(d/log d) for d = 2p. It does not mention Meyer's problem, and does not give the sharp √n or all dimensions.
* It answers MathOverflow 155728 (A. Shamov, 26 Jan 2014, no answers there), which asks whether the smallest projection at identity covariance is bounded relative to the volume. Our file should cite both, and check whether its construction answers that question without the logarithm.
* Already credited: Hosle, arXiv:2607.10881 (upper bound), and Ball, *Shadows of convex bodies*. Zvavitch, arXiv:2608.29505, concerns volume comparison (abstract read), not this ratio.

**Printed wording: NOT RECOVERED.** Only search-engine snippets of the AIM workshop report (aimath.org/pastworkshops/sectionsconvexrep.pdf) were visible. They give: "Another group discussed the following question of M. Meyer. Let K^n_os be the collection of all origin symmetric convex bodies in R^n"; a request for "an asymptotic bound for the quantity", a maximum over K of a minimum over u, v in the sphere, with numerator |P_{v,u^⊥}(K)|, "the projection of K on u^⊥ in the direction v"; and "viewed as a measure of symmetry of convex bodies". One search answer said the denominator is |K ∩ u^⊥|, but my query contained that denominator; another said no denominator was visible. **So the denominator still rests only on the earlier note in this repository.** aimpl.org was reachable; its convexity lists do not contain the problem.

## 4. universalbp: NEW as far as found, with one unresolved source

* Nothing on Hexagon, Zenodo, arXiv, OpenAlex, the web, or among papers citing Alecu–Lozin–Malyshev, Bannister et al., Albert et al. and Atminas et al.
* **arowana92/321-avoiding-superpatterns: README NOT READ.** Search snippets only: "Resolved · Complete Lean 4 disproof of Conjecture 3. For every n ≥ 5,000,000,000, an unrestricted universal host is strictly shorter than every 321-avoiding universal host"; "every avoiding universal host needs at least 14,583,269,520,732,094".
* My inference, not confirmed: at n = 5·10⁹ that number is 0.9975·n^(5/3) and only 0.0006·n². This suggests a lower bound of order n^(5/3), weaker than n². A bound of order n² with a small constant is not excluded. **Someone should open the README before novelty is claimed.**

## 5. ellipse6: NEW as far as found

* Nothing on Hexagon, Zenodo, arXiv, OpenAlex or the web. arXiv:2308.07384 repeats the question: "it would be interesting to learn what is the smallest size of base set…".
* Kincses, arXiv:1701.03333, gives non-representable geometries without the smallest size. The source, arXiv:2206.05636, settles five elements.

## 6. driftpoints: NEW as far as found

* Nothing on Hexagon, Zenodo, arXiv, OpenAlex, the web, or among 16 papers citing Peres–Sousi.
* Closest, neither on double points: Erraoui–Hakiki, arXiv:2306.10922 (hitting probabilities for fractional Brownian motion with drift; also 2112.02085); Zhang–Yang, SSRN 7610621, 14 Oct 2026 (dimension of fibres).

## 7. sylvester, sylvester-uncond: NEW as far as found

* No source treats centrally symmetric bodies or bodies with rotations in R³. The conjecture is listed as "open for d ≥ 3, including d = 3" in google-deepmind/formal-conjectures issue 8507 (late 2026). Marckert–Morin (arXiv:2411.08456, EJP 2026) prove only a flat-floor variant.
* Checked, not on this question: Gardner, arXiv:2612.18950 (text search); arXiv:2608.29975 (ball-convex bodies, abstract); Beck, arXiv:2412.07952 (particular bodies); Ferudun, Zenodo 23392932, 15 Oct 2026 (Meckes's monotonicity question).
* The planar symmetric case is Meckes, arXiv:math/0305411, already cited.

## 8. slicing3d: NEW as far as found

* **Cube, octahedron, at most 8 facets:** no earlier source. Kipp, arXiv:2411.08722v2 (23 Jan 2026), says for n ≥ 3 that "no local maximizers seem to be known (in particular, it seems to be unknown whether simplices are actually local maximizers)".
* **Simplex as local maximiser:** follows from the OpenAI preprint of 5 Oct 2026 ("in each dimension, simplices are the unique maximizers"), as PROOF.md already says.
* **Sharp symmetric case** (the cube is best): no proof found. Kipp–Milman, arXiv:2611.41211 (30 Nov 2026), still states it as a prediction, and prove only a non-sharp bound.
* Consistent with our Theorem 4: Kipp, arXiv:2407.01353, shows that a symmetric polytopal local maximiser with a simplicial vertex "has to be a cross-polytope".
* arXiv:2612.28784 cites Kipp but is on other inequalities (text search).

## 9. thomas2: PARTLY ANTICIPATED

András Pongrácz, *Finite-length permutation modules for free-amalgamation structures of arbitrary arity*, hexagonmath.org/2611.00356v1, dated 10 Nov 2026, posted 12 Nov 2026. Theorem 1.1, for a countable Fraïssé limit of a free amalgamation class in a finite relational language, expanded by a generic linear order:

> "For every field F, every finite set S ⊆ A, and every increasing orbit O of degree d over S, length_{H_S} F[O] = 2^d. Consequently F[A^k] has finite composition length for every k, also after naming finitely many parameters. The same finite-length conclusion holds for the pointwise stabilizer Aut(A_0)_(S) acting on F[A^k]."

* **Covered:** our Corollary 2(a) for finite languages, with exact lengths. 2(c), tournaments, was already known (Yang–Bojańczyk–Klin, Corollary 7.8(ii)).
* **Not found earlier:** homogeneous partial orders (2b), integral Urysohn spaces (2d), infinitely many relations, the general Theorem 1, finite covers (Theorem 3). The paper says Evans's question stays open in general.
* Overlap with an ingredient: Alderliefste, hexagonmath.org/2611.01041 (25 Nov 2026), on exactness for the generic poset with an independent linear order (abstract only; no finite-length statement there).

## 10. hutchmunch2: LARGELY ANTICIPATED

Kripner, Rozhoň, Šámal, Šindelář, Zámečník, *Stationary diffusion on nonnegatively curved graphs*, hexagonmath.org/2611.00052v1, 4 Nov 2026. Theorem 1.3, for a finite connected graph of maximum degree at most D with nonnegative Ollivier–Ricci curvature, lazy walk started from stationarity:

> "E_π d(X_0,X_n)^2 ≤ 4Dn, E_π d(X_0,X_n) ≤ 2√(Dn)", and P_π(d(X_0,X_n) ≥ √(Dn/2)+u) ≤ 3 exp(−u²/(8n)).

Theorem 1.4 gives the same for stationary random rooted graphs, possibly infinite.

* **Covered:** the displacement part of our Theorem A; the diffusive half of B for transitive graphs (4D against our 94d); the unimodular part of C.
* **Not found there:** averaged log-doubling moments, explicit doubling e^{Cd²} for transitive graphs, exhausting balls in C, good centres (D; their Proposition 5.1 is related), the quasi-transitive bound. The every-vertex conjecture stays open there.

## 11. Quick checks

* **pureo: ANTICIPATED for simple matroids.** Yiming Liu, *Pure O-Sequences for Duals of Simple Rank-Three Matroids*, Zenodo 23569812, 22 Oct 2026: "We prove that the h-vector of the dual of every finite simple rank-three matroid is a pure O-sequence." This predates the repository credited in our README (28 Nov 2026). Pullagurla, Zenodo 24908685 (6 Dec 2026), treats weighted cases: at most 7 parallel classes with arbitrary weights, disjoint lines, two intersecting lines, U_{3,s}. No proof for equal class sizes in general was found before the credited repository. Peng–Wu (Zenodo 25168221, hexagonmath.org/2612.01255) claim Stanley's conjecture for all rank-five matroids.
* **riesz: PARTLY ANTICIPATED.** Shiwei Chen, *Exponential Riesz bases on convex bodies*, hexagonmath.org/2612.04016v1 and Zenodo 25392564, 18 Dec 2026, two days before Chen–Zheng. Theorem 1: "If K admits an exponential Riesz basis, then K is a centrally symmetric polytope and every facet of K is centrally symmetric. For d = 2 and d = 3, K admits such a basis if and only if it is a zonotope." Theorem 2: C_α, the 24-cell plus an axis-parallel box in R⁴, has such a basis for all α_i ≥ 0. It says: "Whether central symmetry of a polytope and its facets suffices in general in dimensions at least four remains open here." So the necessity should be credited to Chen as well as Chen–Zheng, and beyond-lattice examples in dimension four are not first here. Our criterion (rank at most d+1) was not found there.
* **hurwitz: NEW as far as found** (genus zero, three parts, all μ). Neighbours on the same conjectures: Abdelli, Zenodo 25156047 (13 Dec 2026, genus 0 with two parts), 25165037 (genus 2, one part), 25305652 (genus 3, one part); Zuo, 24557177, 24567411, 24632400 (Nov 2026); Podoliako, 25424250 (19 Dec 2026, tests). Titles and abstracts only.
* **gaussradon: NEW as far as found.** The n = d+3 case is in the Evidence Press note already cited (also Zenodo 23997793, 6 Nov 2026). Barysheva, arXiv:2612.35067 (21 Dec 2026), treats d+2 linearly mixed Gaussian points, not log-concavity.
* **kahnsaks: NEW as far as found.** Aires, arXiv:2609.30895, *Proof of the Kahn–Saks Conjecture*, is about balanced pairs, not the order polynomial (full text searched for "order polynomial": no match). Known: monotonicity holds when the order polynomial has nonnegative coefficients, e.g. for cell posets of skew shapes (Ferroni–Morales–Panova, arXiv:2503.16403; from a search summary).
* **races: NEW as far as found.** Zhang, arXiv:2610.02216 (v2, 2 Dec 2026), gives an exact diameter for realising all sizes of hA with |A| = 4 (Nathanson's Problem 3), a different quantity. Péringuey–de Roton, arXiv:2505.11233, is on sumset races (title only).
* **ryz15: NEW as far as found.** Ferudun, Zenodo 23383408 (15 Oct 2026), is on maximal-perimeter sections near the ball, a different question.

## Suggested README changes

1. meyer: cite He (deleted Zenodo record) and MathOverflow 155728; keep the caveat about the denominator.
2. pureo: credit Yiming Liu (22 Oct 2026) before the GitHub repository, and mention Pullagurla.
3. riesz: credit Shiwei Chen (18 Dec 2026) for the necessity and the four-dimensional examples.
4. universalbp: state that the README of the related repository has not been checked.
