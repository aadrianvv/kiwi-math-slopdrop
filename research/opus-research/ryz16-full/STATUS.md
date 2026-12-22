# Ryabogin–Yaskin–Zvavitch Question 16 for all convex bodies: status

**AI-generated research draft, 22 December 2026. Not peer reviewed.**

**Question** ([survey](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf)): "Let K be a convex body and t a continuous function on the sphere S^{n−1}. Assume that for every ξ ∈ S^{n−1} the (n − 1)-dimensional body K ∩ {x ∈ R^n : ⟨x, ξ⟩ = t(ξ)} has a center of symmetry. Is then K centrally symmetric?"

**Verdict: NOT SOLVED for general convex bodies. No counterexample found.** `PROOF.md` proves the answer yes for
1. bodies of revolution and their affine images, d ≥ 3, every continuous t (no parity; the planes for one half meridian are enough);
2. bodies in which all but countably many boundary points lie in facets, d ≥ 3 (no continuity needed);

and shows that continuity of t cannot be dropped in general (a ball with a small cap cut off, |t| constant and t odd).

## Recheck of ../ryz16/PROOF.md

All steps of Theorems 1–3 there were rederived by hand. No error found. The points that looked most delicate hold: a limit of blow-ups with vanishing height term always exists (Lemma 5); a function growing faster than linearly at a point has a strict local extremum of t there (Lemma 2(3)); closedness of S₊ when the plane is a facet plane (Lemma 1, Case 3); the use of (O) only for exchanging S₊ and S₋.

Where the hypotheses are used:
* **(O)** only to get D = S₊ ∩ S₋ ≠ ∅ on each great circle. Without it S₊ = S² is not excluded, and for an ellipsoid with t = const ≠ 0 this happens. So this case contains a weak form of the Bianchi–Gruber conjecture, which is open.
* **(U)** only to get one common centre for all ξ ∈ D.

## Examples showing which arguments cannot work

* *Moving centres on a whole great circle.* Let N be a planar convex body of constant width in {z = 0}, not symmetric, and K = N + unit ball in R³. For every horizontal ξ the vertical plane containing the double normal of N orthogonal to ξ cuts K in a stadium with centre in z = 0. The planes depend continuously on ξ, the choice is odd, the sections are translates of ½(L ∩ ξ^⊥), and the centre is not constant. So D may contain a great circle although K is not symmetric. Nearly vertical planes must be used. A second-order expansion excludes them where N has different radii of curvature at opposite points; this gives nothing on the singular part of the curvature measure. The hexagonal prism of ../ryz16/STATUS.md is a case where nearly vertical planes also work.
* *Almost a counterexample without parity.* K = unit ball ∩ {α ≤ z ≤ β}, z_m = (α+β)/2 ≠ 0. Planes at angle φ to the axis cut K symmetrically if they miss both flat faces, or if t cos φ = z_m. For z_m > 0 the curve t = z_m/cos φ joins horizontal planes through the middle to small caps, so t can be chosen continuous outside a cap about −e, whose size is that of the bottom face. It cannot be closed up: planes crossing the flat faces need t > 0 for φ < π/2 and t < 0 for φ > π/2. All local conditions hold, and the obstruction is global. In PROOF.md it appears as the sign of aB.

## Dichotomy suggested in the task

"Isolated diameter direction or many" is not the right split: strictly convex bodies of constant width have unique longest chords in each direction and are already covered by Theorem 1 of ../ryz16. What matters is parallel boundary segments in opposite support planes. They come from pairs of parallel facets or from one-parameter families of parallel edges.

## Structural statements (sketches only, not proved in this folder)

* (F) If H(ξ) crosses the relative interior of a 2-dimensional facet T of K ⊂ R³ with normal n, then K has a facet T' with normal −n and the centre of the section lies midway between the two facet planes. For generic ξ this follows as in Section 3 of PROOF.md, except that one must also exclude that the opposite segment is an edge in no facet. A sketch of that step uses that a convex surface piece cannot have edges parallel to a fixed plane with varying direction.
* (G) From (F): tilting from n, the first planes that touch T touch T' on the other side, so faces of T and T' in opposite directions have equal length. If T and T' are both polygons, T' is a translate of −T.
* (F) and (G) would exclude the hexagonal prism directly. They give nothing when T and T' have curved edges.

## Unproved claims that would finish the problem

1. (t odd.) For every ξ there is c with c + ½(L ∩ ξ^⊥) ⊂ K. (Lemma 4 of PROOF.md then applies.)
2. (H(ξ) ≠ H(−ξ) on a great circle.) In the open set S₊ \ S₋ the section boundary consists of arcs of quadrics and pairs of parallel segments, or a similar local classification. Known local types with a 2-parameter family of planes: one quadric; planes through a local centre; two quadrics whose equations differ by an affine function (for example a lens of two unequal balls); pairs of parallel planes; a centrally symmetric cylinder; some combinations. We do not know whether the list is complete, and t and ∂K have no a priori smoothness.

## Bifurcation mechanism of ../gardnerperim

It does not carry over at the ball, by a linearised calculation (not a proof of a nonlinear statement). For t = const = t₀ ≠ 0, a perturbation εY of the ball keeps the sections symmetric to first order only if on every circle x·ξ = t₀ the odd part of Y is a first harmonic. For spherical harmonics of degree k this needs P_k^m(t₀) = 0 for all odd m with 3 ≤ m ≤ k. For k ≥ 3 this fails, since P_k^k ≠ 0 (k odd) or P_k^{k−1} ≠ 0 (k even). So only degrees k ≤ 2 remain, which are the ellipsoids. The condition is a function on each circle, not one number per plane, so a single sign change produces no kernel.

## Dead ends

* Counterexamples of revolution: excluded for every continuous t by Theorem 1 of PROOF.md.
* Balls cut by several slabs, prisms, unions of quadric caps (hand analysis, not exhaustive): the centre must lie on the middle plane of every slab that is crossed, and this blocks the change from one type of section to the next.
* A Sard-type argument for the centre on D (idea 2 of ../ryz16/STATUS.md): with C^{1,1} boundary it gives |c(ξ) − c(η)| ≤ C|ξ − η|² where the normals along the section span R³. It gives no control where K touches a cylinder along the section, as for N + ball above.

## Literature search (22 December 2026)

No solution found. Searched: arXiv API (author lists for Ryabogin, Yaskin, Zvavitch, Myroshnychenko, Alfonseca, Montejano, Morales-Amaya; phrases "symmetric sections", "centrally symmetric sections", "false centre", "characterizations of ellipsoids", Bianchi–Gruber), Crossref, OpenAlex, zbMATH Open, Zenodo, the hexagonmath.org front page, and four web searches, two of them with "2026". Closest items:
* Montejano, "Two applications of topology to convex geometry" (2004), Theorem 1.2: strictly convex K ⊂ R³, odd t, sections meeting in pairs inside K (as described in ../ryz16; not reread here).
* Montejano–Morales-Amaya, "Shaken false centre theorem, I" (Mathematika 54, 2007): assumes K origin-symmetric (zbMATH review; also Theorem 2.4 in arXiv:2603.29130).
* Morales-Amaya, "Convex bodies with centrally symmetric sections", arXiv:2307.07624v3, J. Geom. 2026: assumes K centrally symmetric and strictly convex, planes tangent to a ball.
* arXiv:2603.29130 states the Bianchi–Gruber conjecture for strictly convex K. The surrounding text says dimension three was verified, but the theorem it quotes assumes K origin-symmetric.

Not reached or not done: the full text of Bianchi–Gruber (1987) and of the 2007 paper; the full list of papers citing the survey; a full-text search of hexagonmath.org. The arXiv author lists for Nazarov and Cordier were checked by title in math.MG only.

## Files

* `PROOF.md` — Theorems 1 and 2, Proposition 3.
* `check_revolution.py` — floating-point sanity checks. Run `python check_revolution.py`. Expected: 1.0000 for the slab [−0.8, 0.8], values between 0.58 and 0.85 for the others, `True` for the discontinuous example, and three positive minima for the linearisation.
