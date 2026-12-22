# Sylvester–Blaschke random simplex problem in dimension three: status

AI-generated research draft. Not peer reviewed, not yet refereed independently.

**Question.** For a convex body K in R^3 let S(K) = E|conv(X_0,..,X_3)|/|K|, X_i independent uniform in K. Is S maximal exactly for tetrahedra, with
value 13/720 − π²/15015? Source: [Campi–Colesanti–Gronchi 1999](https://rendiconti.dmi.units.it/volumi/31/06.pdf); value: Buchta–Reitzner 2001.

**Verdict: PARTIAL.** The conjecture is not solved. No counterexample was found.

## Proved in PROOF.md
* **Theorem A′.** If T/(1+ε) ⊂ K ⊂ T, ε ≤ 1/400, T a tetrahedron with centroid 0, and K contains the centroids of the facets of T, then
  S(K) ≤ S(T) − |T∖K|/(800|T|). It also holds for every K within factor 1 + 5·10⁻⁵ of a tetrahedron. Uses an exact integer computation (gbounds.cpp, kappa.py).
* **Theorem B.** The cube is a strict local maximiser of E|conv(X_1..X_n)|^p/|K|^p among origin-symmetric bodies in R^d, for all d ≥ 2, n ≥ d+1, p ≥ 1. No explicit neighbourhood.
* **Theorem C.** S attains its maximum over polytopes in R^3 with at most six vertices, at a tetrahedron, a combinatorial triangular prism, or a combinatorial octahedron with no planar equatorial 4-cycle. With at most five vertices: only at tetrahedra.
* Theorem A (local maximality of simplices, all d, n, p, no explicit neighbourhood) is reproved only to get the constants. It was already in `research/sylvester-sharp-local/PROOF.md`.

Relation to other results in the repository: see the paragraph "Relation to earlier work" in PROOF.md.

## Steps most likely to be wrong
1. Lemma 3 (the constant κ): conditioning on the gauge N and applying Lemma 1 on the facets of the facet.
2. Section 6: the exact lower bound for κ (Jensen bounds and the code) and the constant C.
3. Lemma 8 (convexity of the sheared polytope, strictness), and the list of the seven types of 3-polytopes with six vertices.

## What was checked
* κ: exact lower bound 0.004312. A Monte Carlo search over functions a = (affine)_+ gave ∫φa/∫a ≥ 0.0060, consistent with it. The computed enclosures of φ at the centre, edge midpoint and vertex agree with Monte Carlo and with the exact vertex value.
* Theorems A and B for n = 4, p = 2, d = 3: 4000 random bodies each (p2check.py); least observed (relative loss)/(missing volume) 0.66 near the simplex, 0.39 near the cube.
* The proofs were reread by their author only.

## Numerical search (floating point with sampling error, evidence only)
* S(K)/S(T), standard error about 0.0003 (table.py): square pyramid 0.907, wedge over a square 0.883, triangular prism 0.883, pentagonal pyramid 0.887, triangular bipyramid 0.867, cube 0.795, octahedron 0.784; triangular frusta with ratio 0.1, 0.25, 0.5, 0.75: 0.998, 0.978, 0.926, 0.892.
* Truncated tetrahedra conv(A,B,C,aA,bB,cC), 50 parameter triples from {0.1,0.3,0.5,0.7,0.9} (c also 1), standard error 0.0012 (prismgrid.py): all below 1; largest 0.9973 at (0.1,0.1,0.1).
* Gradient ascent from random polytopes (ascent.py): 201 runs, started from 6 (37 runs), 7 (44), 8 (60) and 10 (60) random points. All ended at a tetrahedron. The program deletes a vertex when that removes less than 0.2 % of the volume, so it could miss a weak local maximum. The 6- and 7-point batches were cut at a time limit.

## Where the attack stops
* **Local to global.** The first-variation argument needs symmetry of φ on each facet, which holds for the simplex and the cube but not for a general polytope.
* **Few vertices.** Triangular prisms and generic octahedra admit no movement as in Lemma 8. Excluding them needs a comparison of values: 3 parameters for prisms, 6 for octahedra. A rigorous grid for prisms is delicate because S = S(T) on a whole part of the boundary of the parameter cube (one of a,b,c equal to 0, or two of them equal to 1).
  By Lemma 1 of `../sylvester-uncond/PROOF.md` only bodies with L_K³ > 0.8799 L_T³ need to be considered there. This was not carried out.
* **Shaking.** Moving all chords in a direction down to a plane is not the end point of a volume-preserving movement symmetric about the body, so convexity along movements does not show that it increases S. Only Lemma 8 movements were used.
* **Seven or more vertices.** No reduction. The class of polytopes without such movements grows with the number of vertices.

## Files
`PROOF.md`; `gbounds.cpp`, `kappa.py`, `g24.txt` (exact certificate for Theorem A′, commands in PROOF.md, Section 8); `p2check.py`, `table.py`, `prismgrid.py`, `ascent.py` (exploration).
