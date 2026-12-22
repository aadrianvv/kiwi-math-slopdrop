# STATUS (AI-generated draft, not peer reviewed)

Lassak's Problem 10 (arXiv:2012.13652v3, p. 33): full proof written, answer yes for all convex bodies in S^d, d >= 2.
See PROOF.md. It awaits independent refereeing; section 10 lists the steps to check first.

Numerical checks: `python check_formulas.py` (expected: A about 5e-7, B about 4e-9, D negative, about -6e-6).

Outline (D = polar of C, pairs = double normals of D):
1. diam D > pi/2: short direct argument (section 2).
2. diam D <= pi/2: curvature of D at almost every boundary point is at least cot(length of its pair) (Lemma 2).
3. For p with farthest distance < pi/2, the extent function h of D seen from p is log-concave along arcs of normals at p, so all
   partners of p have one length (section 5). That length is locally constant (section 6).
4. A perturbed version of 3 handles points having a partner at distance pi/2 (section 7).

Dead ends, heuristic only (not proved in PROOF.md):
- Counterexamples among bodies of revolution: a meridian section inherits the hypothesis, so the case d = 2 rules them out.
- Counterexamples with diam D = pi/2 and a region of shorter double normals: a point z of D orthogonal to p is orthogonal to the
  partner of p as well, which blocks the construction.
- The Euclidean analogue is false (box), so any proof must use positive curvature.
