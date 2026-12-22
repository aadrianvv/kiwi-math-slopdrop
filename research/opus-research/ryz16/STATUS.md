# Ryabogin–Yaskin–Zvavitch Question 16 in dimension three: status

**AI-generated research draft. Not peer reviewed.**

**Question** ([survey, §8, p. 9](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf)): "Let K be a convex body and t a continuous function on the sphere S^{n−1}. Assume that for every ξ ∈ S^{n−1} the (n − 1)-dimensional body K ∩ {x ∈ R^n : ⟨x, ξ⟩ = t(ξ)} has a center of symmetry. Is then K centrally symmetric?" No parity of t is assumed in print.

**Verdict: PARTIAL.** See `PROOF.md`. Proved in dimension three:

* bodies in which every direction has a unique longest chord (all strictly convex bodies, and more), for t odd, or only with t(−ξ) = −t(ξ) somewhere on each great circle;
* all polytopes (every dimension from three), with no condition on t;
* for all convex bodies and such t: every great circle contains a ξ whose section is a translate of half the central section of K − K.

**Open:** bodies that are not polytopes and have two parallel boundary segments in opposite support planes (for odd t); and functions t with H(ξ) ≠ H(−ξ) on a whole great circle.

## Why the earlier note stops at dimension three

For d ≥ 4 and odd t, a plane of the family passes through the two ends of a longest chord and any third point of K. In dimension three only one condition besides the chord can be met. The note for maximal sections gets around this with the stationarity ∫q = 0, which forces the even part q_e of the slope to vanish. For general t there is no such equation. What survives is that q_e has one sign (Lemma 5). The sign flips with ξ → −ξ, and connectedness of great circles gives enough sections with q_e = 0.

## The missing step

Let D be the closed set of directions with P(ξ) − c(ξ) = ½(L ∩ ξ^⊥), L = K − K. K is symmetric if and only if one point can serve as c(ξ) for enough ξ in D. For ξ, η in D the points c(ξ), c(η) are midpoints of two longest chords in the direction ξ × η. Without uniqueness of longest chords they can differ.

**Unproved claim.** If t is odd and continuous and all P(ξ) are two-dimensional and symmetric, then for every ξ there is a point c with c + ½(L ∩ ξ^⊥) ⊂ K. (This would finish the odd case, by the end of Section 6 of `PROOF.md`.)

## Obstruction: a local argument near D is not enough

Let M be a hexagon with three pairs of parallel opposite sides that is not centrally symmetric (for example an equilateral triangle with equal small corners cut off), and K = M × [−1, 1]. Then K is not symmetric, but there is a continuous odd t, defined near the great circle of horizontal ξ, for which all sections are symmetric and diametral, with non-constant centre:

* Let v_i, v_i' be opposite vertices of M and c_i their midpoint. The sides at v_i are parallel to those at v_i', so near these two vertices K is symmetric about (c_i, 0). Planes through (c_i, 0), almost vertical and almost parallel to v_i v_i', have symmetric sections.
* Between two such directions the plane crosses two parallel side faces, the top and the bottom. The section is a parallelogram for any offset, so the plane can move continuously from c_i to c_{i+1}.

The failure shows only for planes far from vertical (Theorem 2 of `PROOF.md`). So a full proof needs directions far from the set where the centre moves.

## Ideas tried on the remaining case (heuristic, not proofs)

1. *Connected part of D.* D contains a closed connected symmetric set D' that meets every great circle (Borsuk–Ulam plus continuity of Čech cohomology). It would be enough to show that c is constant on D'.
2. *Sard-type estimate.* For ξ, η in D and points w, w' of ½∂L in ξ^⊥, η^⊥ with normals n, n', |n·(c(ξ) − c(η))| ≤ (n − n')·(w − w'). A covering argument with the mean curvature measure of L suggests that c(D') has zero length, so c is constant, except on the part of D' where L lies in a cylinder L ∩ ξ^⊥ + Rζ touching L along the whole section. The estimate was only sketched.
3. *The cylinder part.* With L smooth and curved along such sections, and c moving, a second-order expansion for tilted planes gave a contradiction: the half-width as a function of height would have to be strictly convex, but it is concave. This used non-zero curvature. It gives nothing where the curvature measure is singular, and flat pieces as in the hexagon need planes far away.
4. *Sections that are not diametral.* The local equation Cᵀν = q_e w − q_o p has non-symmetric local solutions, for example two spheres of different radii cut in congruent circles, together with two parallel planes at equal distance from their radical plane. So no pointwise or purely local classification can give symmetry.

## Literature search (22 December 2026)

* Montejano (2004), "Two applications of topology to convex geometry", Theorem 1.2: strictly convex K in R^3, odd continuous t, and every two sections meeting inside int K. Closest prior result.
* Montejano–Morales-Amaya (2007), "Shaken false centre theorem": assumes K origin-symmetric and concludes that K is an ellipsoid (as quoted in arXiv:2501.06337, Theorem 3.5). Not a solution.
* arXiv:2307.07624 (Morales-Amaya), arXiv:2501.06337 (Alfonseca–Zawalski), arXiv:2603.29130 and arXiv:2207.13294 treat related conjectures; arXiv:2207.13294 calls the Bianchi–Gruber conjecture open, while arXiv:2603.29130 says dimension three was verified by the 2007 shaken false centre theorem; as quoted there, that theorem assumes K origin-symmetric, so it does not answer Question 16. arXiv:2609.27192 (Myroshnychenko–Ryabogin–Saroglou) is about planar projections. Read only in part (abstract and keyword search).
* arXiv listings since 2025 for Ryabogin, Yaskin, Montejano, "false centre", "symmetric sections": no solution found by title. Web searches with "2026", and a text search of the hexagonmath.org front page: nothing. One Zenodo search (convex, sections, symmetric, with Gruber, Ryabogin or Yaskin) returned one unrelated record. Not an exhaustive search.

## Files

* `PROOF.md` — the theorems and proofs.
* `check_local.py` — floating-point check of the local lemmas (output described in `PROOF.md`, Section 7).
