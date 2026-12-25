# Referee report on `smoothreduced/PROOF.md`

AI-generated review of an AI-generated draft; not a journal peer review. Date: 25 December 2026.

## Verdict

| Item | Mathematics | Remark |
|---|---|---|
| Theorem (one supporting hyperplane at one diametral endpoint ⇒ constant width) | **Correct** as written | no repair needed |
| Corollary 1 (smooth reduced ⇒ constant width; with Prop. 4 an equivalence) | **Correct** | **the statement is not new**, see below |
| Corollary 2 (not constant width ⇒ both endpoints of each diametral segment singular) | **Correct** | |
| Literature claim "No answer to the question was found" | **Must be changed** | an earlier source states Corollary 1 |

**Main finding.** Corollary 1 is already stated, for R^n, S^n and H^n together, as Corollary 7.0.6 (p. 60) of Á. Sagmeister's PhD thesis *Geometric inequalities in spaces of constant
curvature* (ELTE Budapest, dated 2023, defended 8 February 2024, [doi:10.15476/ELTE.2023.318](https://doi.org/10.15476/ELTE.2023.318)): "Let K ⊂ M^n be a smooth reduced convex body of thickness w.
Then K is of constant width w." The chapter is described as unpublished joint work with K. J. Böröczky and A. Freyer. The thesis works with another width (the "extended Leichtweiss width") but says that "one could also
work with the Lassak width for the statements of this chapter". Its proof, as printed, has a gap in H^n, exactly at the point that the reviewed proof handles (section "The thesis" below). So the
reviewed text can claim a complete proof and a stronger local statement, but not the first announcement of the answer.

## The numbered points

**1. Step 1.** Rederived; correct.
- Z_n is a convex body: every interior point of R is strictly on q's side of J, so it is interior to Z_n for large n. It is a proper subset, since p ∉ Z_n.
- Every x ∈ R∖{p} is strictly on q's side of J (F2), so x ∈ Z_n for large n.
- The minimum Δ(Z_n) is attained, so H_n exists, supports Z_n, and has all of Z_n at distance < Δ. All H_n meet the compact set R, and the hyperplanes meeting a compact set form a compact
  family (also with a choice of side). For the limit: R ⊂ H⁺; dist(x,H) ≤ Δ on R∖{p}, hence on R; and H ∩ R ≠ ∅. A hyperplane that meets R and has R on one closed side misses int R, which is Lassak's definition of support. So width_H(R) ≤ Δ, hence = Δ.
- Case p ∉ H, dist(p,H) < Δ: p is strictly inside H⁺, and (x,H) ↦ signed distance is jointly continuous. So a fixed neighbourhood U of p is, for large n, inside H_n⁺ and at distance < Δ from H_n.
  With R∖Z_n ⊂ U, all of R lies in H_n⁺ at distance < Δ. H_n meets R because it meets Z_n. So H_n supports R with width < Δ, a contradiction. The case is impossible, as claimed.

**2. Fact F3.** Correct. J′ and H have the common perpendicular ph, so they are ultraparallel with dist(J′,H) = |ph| = w. If x is strictly beyond J′, its perpendicular segment xx′ to H crosses J′ at g ≠ x; x′ is also the foot of g, so
dist(x,H) = |xg| + |gx′| > w. This is the step where curvature could matter, and negative curvature helps: the equidistant surface lies on H's side of J′, touching it at p. For convex bodies F3 is also Lemma 3 of arXiv:2306.04412.
That R lies on the same side of J′ as h is part of F3. Since int R ≠ ∅ and J′ = J, the points h and q are strictly on the same side of J, so the two normals at p give one ray.

**3. Definitions.** Read in arXiv:2306.04412v4. Width_H(C) is defined as the distance from H to a farthest ultraparallel supporting hyperplane. Proposition 1 says that this is the maximum distance from H to a point of C, and Proposition 2 is the equidistant-surface version.
Thickness (attained minimum), reduced, constant width and smooth ("at every boundary point of C exactly one hyperplane supports C") are used exactly as Lassak defines them. The question is quoted correctly (p. 11).
I rechecked the proof of Proposition 1: a farthest point j gives an ultraparallel supporting hyperplane at that distance, and none is farther because any such hyperplane touches C. I also rechecked Proposition 4 (constant width ⇒ reduced), which the equivalence in Corollary 1 needs. It is right, but it should cite Lemma 2 of that paper, not Lemma 1.
F1–F3 are all valid for this width. The proof never treats the region "distance ≤ w" as bounded by a hyperplane, except through the one-sided inclusion F3.

**4. Hyperbolic versus Euclidean intuition.**
- Nearest-point projection: unique and orthogonal in H^d; every use is legitimate.
- Convexity of the distance to H along geodesics is not used.
- F2: J is tangent at p to the ball B(q,D). In H^d a ball lies strictly on one side of a tangent hyperplane apart from the contact point (hypotenuse longer than leg). Correct.
- Limits of hyperplanes: see point 1.
- "The foot of p on H lies inside pq" is false in general. In the reduced rhombus the foot lies outside R. In the proof it is deduced from J′ = J together with |ph| = Δ < D, and that deduction is correct. The line pq then meets H orthogonally at h, and only there, so p and q are strictly separated by H.

**5. Reducedness step.** Correct. Only the strict inequality Δ(Z_n) < Δ(R) is used. No continuity theorem for Δ is needed: the passage to the limit is done pointwise on R∖{p}, and the lower bound width_H(R) ≥ Δ(R) is the definition.

**6. Test cases.** `check_examples.py` (floating point, H², illustration only) cuts caps at a diametral endpoint p and finds the minimal supporting line of the rest.

| Body | Δ | diam | Alternative that occurs at p | Angle between J′ and J |
|---|---|---|---|---|
| regular triangle, circumradius 1 | 1.4010 | 1.7877 | dist(p,H) = Δ, H = opposite side | 20.5° |
| rhombus, half-diagonals 0.4 and 1.8 | 1.064 | 3.600 | dist(p,H) → Δ, H through an end of the short diagonal | 41.8° |
| quarter disc, r = 1 (80-gon arc) | 0.9999 | 1.5134 | dist(p,H) = Δ, H = the other straight side | 32.9° |

In each case Step 1 and F3 hold, J′ and J are two different supporting lines at p, and the argument stops exactly at "Hence J′ = J", which is the smoothness hypothesis and nothing earlier. I checked by hand that
a disc and any other body of constant width (Reuleaux polygons, named by Lassak) have D = Δ, so the contradiction hypothesis D > Δ never starts. I did not verify that this particular rhombus is reduced; that such rhombi exist is reported by Lassak from Böröczky, Freyer and Sagmeister.

**7. Other spaces.**
- E^d: the argument transfers word for word (J′ ∥ H, F3 trivial). It gives Groemer's theorem, and a local form consistent with the reduced bodies I know (regular triangle, quarter disc: all diametral endpoints singular). Nothing false results.
  Groemer's theorem is not deep once one has Lassak's 1990 theorem that a supporting hyperplane of minimal width passes through every extreme point: smoothness then gives width Δ at every supporting hyperplane. So the short length is not suspicious.
- S^d: **not** word for word. The pointwise F3 fails there, because the equidistant surface lies beyond J′. For convex bodies the conclusion survives when p is a farthest point of R from H at distance < π/2: moving from p into the far side of J′ increases the distance to first order.
  With that change the proof works when diam R < π/2, in agreement with Lassak's spherical Theorem 5. For diam ≥ π/2, F2 and the cap construction need a separate argument. The author claims nothing for S^d.

## Relation to arXiv:2403.07900

Confirmed: Theorem 1 there says that for each extreme point e of a reduced R ⊂ H^d some supporting H has H or its equidistant surface E_H(R) supporting R at e, with strip thickness Δ(R). Step 1 is the case e = p. The paper does not mention smooth bodies.
(Published as Rocky Mountain J. Math. 56 (2026), no. 5, 1357–1361; I read arXiv v2 only.) Given that theorem and Lemma 3 of 2306.04412, the reviewed Theorem follows in about five lines (Step 2). The new idea is to apply it at a diametral endpoint.
It is not an immediate corollary, since at a general extreme point the second alternative gives no information about the width at that point. The right size for this result is a short remark or note.

## The thesis (Sagmeister 2023), Chapter 7

- Lemma 7.0.5: at each extreme point z of a reduced K there is a "thickness strip" (H and an equidistant surface at distance w) supporting K at z. This is the same content as Lassak's later Theorem 1.
- Corollary 7.0.6: proved in one line, "a direct consequence of Lemma 7.0.5, Theorem 6.1.1 and Lemma 6.0.7". The first of the two cited results says that constant width is equivalent to w(K,H) = D for all supporting H; Lemma 6.0.7 is stated for S^n only.
- **Gap in H^n.** If z lies on the equidistant side of the strip, the unique supporting hyperplane at z is the tangent hyperplane J′, and the lemma does not give w(K,J′) = w. This inference is wrong for a general body: for the rhombus above, at an end z of the long diagonal, H has width 1.064,
  but the hyperplane J′ through z orthogonal to the perpendicular from z to H supports the rhombus with width at least 3.31 (the distance from the other end). Smoothness has to be used in another way, for example as in the reviewed proof.
- The blanket remark about the Lassak width is not reliable for the whole chapter. Claim 7.0.3 (a centrally symmetric reduced body is a ball) is false for that width because of the reduced rhombi which the same authors found.
- The later joint paper (arXiv:2502.04427, v1 and the current version) contains neither the corollary nor the lemma.

**The reviewed method also closes the thesis version.** For the extended width, w(K,H) = max_K s_H − min_K s_H for every hyperplane H meeting K, where s_H is the signed distance; the thickness w is the minimum over all such H; K is reduced and has one supporting hyperplane J at the diametral endpoint p.
Take Z_n as in Step 1 and H_n meeting Z_n with w(Z_n,H_n) < w; let H_n → H. The functions s_{H_n} converge uniformly on K and Z_n → K, so w(K,H) ≤ w, hence w(K,H) = w. If min s_H < s_H(p) < max s_H, then for large n the extrema of s_{H_n} on K are attained in Z_n, so w(K,H_n) = w(Z_n,H_n) < w, a contradiction.
Orient H so that s_H(p) = max s_H = a ≥ 0. If a = 0, then H supports K at p, so H = J and D = dist(q,J) ≤ w. If a > 0, F3 gives J′ = J, the line pq is orthogonal to H, and s_H(q) = a − D ≥ min s_H = a − w, so D ≤ w. In both cases D ≤ w.
Since w ≤ w(K,H) ≤ D for every H meeting K (join a highest and a lowest point by a segment, which crosses H), all these widths are equal. ∎ So the answer is "yes" for both readings of "reduced".

## Requested changes to PROOF.md

1. Cite the thesis, Corollary 7.0.6, in the verdict and in the credits, and withdraw "No answer to the question was found". Suggested wording: "The statement of Corollary 1 appears in Sagmeister's thesis (2023) with a one-line proof that does not treat the case where the extreme point
   lies on the equidistant side of the strip; we give a complete proof and a local strengthening."
2. Attribute the reduced rhombus to Böröczky, Freyer and Sagmeister (Lassak credits them), not to Lassak.
3. Note that F3, for convex bodies, is Lemma 3 of arXiv:2306.04412, and add the journal reference of 2403.07900.
4. Optional: say in Remark 1 that the spherical case is not covered word for word.

## Literature searched

- OpenAlex, works citing the source (9): Fodor–Robock–Sagmeister 2602.19300; Fodor–Sagmeister 2606.02882; Sagmeister 2410.03666 and 2403.11360; Lassak 2401.07831 and 2403.07900; Sagmeister's thesis; a 2026 activity survey in Polish by Lassak; an unrelated paper on Pareto sets. I searched all but the last for the smooth question; only the thesis has it. OpenAlex lists no work citing 2403.07900.
- Also searched for "smooth": 2303.16814, 2502.04427 (v1 and current), 2409.07036 (Lassak–Musielak, spherical; quotes the spherical theorem only), 2606.28612 (Euclidean), and 2612.11865 (Pan–Jin, *Heil's Conjecture*, 3 December 2026: strictly convex reduced ⇒ constant width in E^d; Euclidean only, I did not check its proof).
- zbMATH Open (author and topic queries), Crossref, arXiv listings, and general web searches including Zenodo and hexagonmath.org by general search engine: no other answer. No Chen–Hou–Jin paper on the hyperbolic case turned up; the one found is spherical.

**Not reached:** Semantic Scholar (rate limit, HTTP 429); the journal version of the source at Springer (HTTP 503); the Project Euclid page of 2403.07900 (bot block, not pursued); zbMATH review texts (licence); G. Horváth's and Jerónimo-Castro's papers were seen as listings only. The full manuscript [B] of Böröczky, Freyer and Sagmeister cited in the thesis was not found.

## Not checked

The journal texts; whether that manuscript contains a fuller proof of Corollary 7.0.6; other hyperbolic notions of width; the proofs in the thesis outside Chapter 7 and Theorem 6.1.1; reducedness of the numerical rhombus. The numerics illustrate the argument and prove nothing.

Command: `python check_examples.py` (needs numpy, a few seconds; prints Δ, the diameter and the angle between J′ and J for caps of depth 0.1, 0.01 and 0.001). At depth 0.001 the quarter-disc angle is 36.7°, not 32.9°, because the arc is replaced by a polygon whose edges are longer than the cap.
