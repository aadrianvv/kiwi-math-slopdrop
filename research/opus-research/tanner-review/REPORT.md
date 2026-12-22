# Referee report on `research/opus-research/tanner/PROOF.md`

*AI-generated referee report, not a human peer review. Date 2026-12-22.*

**Claim refereed.** Conjecture 1 of R. M. Tanner, Pacific J. Math. 52 (1974), p. 615, holds in dimension 3 for every tetrahedron S,
every size of the regular tetrahedron and every r_0. When 1/3 < b/r_0 < 1/sqrt 3, equality holds only for copies congruent about 0.

## Verdict: CORRECT (optional wording fixes only)

I rederived every formula and every step by hand and found no gap. The five certified inequalities are the ones the proof uses. The script
reruns (five `True`, 2 s), and a separately written certification confirms all five. Direct numerical tests found no counterexample.
The result covers n = 3 only. Tanner's conjecture is stated for all n, and STATUS.md rightly says PARTIAL.

## 1. Statement
Compared with the page image of p. 615. The quotation, the direction (s-hat(r_0) <= s(r_0)) and the equality of the two integrals are as
printed. S is "an arbitrary simplex" and only S-hat is centred, so S need not contain 0, and its facets may miss the ball. Both cases are
covered (b_i >= 1 in the Cell Theorem and Section 7; 0 not in int P in Section 6). Degenerate S is not a simplex, and nothing is claimed for it.

## 2. Reduction
kappa depends only on the reference inradius b_0. J(P) >= J(T_{b_0}) for all P, together with v(P) = v(T_{b_0}), gives s(P) >= s(T_{b_0}) at
once. The sign of kappa and attainability of the constraint play no role. The ranges b <= 1/3, [1/sqrt 3, 1) and b >= 1 are handled separately
and correctly. The bijection b_0 <-> beta_0, the monotonicity of k, 0 < kappa < 3 and 0 < c < 1 check out.

## 3. Cells
On a ray leaving through the plane at distance b the contribution to J is G_b; checked. No Jensen or concavity step over the cell areas
is needed: the constant lambda is a linear multiplier for area, and the four areas sum to 4 pi. The Cell Theorem is a bound for every (b, Delta)
separately. All positions of the plane and the cap are inside one formula (cap inside the cell, cap crossing its edges, plane missing the
ball). Formulas (2.1)-(2.4), (3.1)-(3.3) and the h- and b-derivatives were rederived and agree.

## 4. Lemmas
- **Lemma 1.** Attainment: all four sides and the bad corner (0, pi/2) are correctly bounded. The critical system reduces to (3.1), (3.2).
  Uniqueness: U' + V'/kappa is affine in 1/kappa, so (a) and (b) suffice. The reduction of (b) to H > 0 is right. H(0) = H'(0) = 0 confirmed by
  hand (both terms equal 3 sqrt 3 delta to first order).
- **Lemma 3.** The variation gives int_e g p = 0. The exclusion of hemispheres and lunes is right, including h = theta_b (the inner normals
  whose hemisphere contains C form a cap of radius pi/2 - theta_b > 0, so a second hemisphere can cut Delta outside C). The sign-change
  argument forces both points +-l_c into each edge, so the vertices are equidistant from u.
- **Lemma 4.** The identity was expanded by hand and is correct. kappa <= 2 and lambda >= 0 are used exactly where stated.
- **Section 5(iii).** n'(h) = d_h Phi (the alpha-terms cancel), its sign on (0, h_b), the limit at h -> 0, the bound for tau^-, and the
  counts with one and two bad edges (including h_b = 0) are correct. So are u outside Delta and (lambda < 0, b < 0.3).
- **Equality** is correctly traced: adjacent centres are at angle 2 h_0, whose cosine is -1/3.

## 5. Section 6 (0 not interior) and the 2.2% margin
Rederived: the area element R_S^2/D, the pointwise comparison with parameter kappa' = kappa/nu, E' and the monotonicity of Q, (6.2), the four
bounds for mu, and the monotonicity of j. P has at most three facets missing z, because z is on the boundary. All correct.

Margin recomputed with separate code, by brute maximisation over b and the triangle size (no critical-point formulas):
kappa = 0.01, 0.05, 0.1, 0.3, 0.6, 1.0, 1.4, 1.8 give max ratio 0.9724, 0.9648, 0.9553, 0.9178, 0.8656, 0.8103, 0.7727, 0.7534. With the crude bound,
kappa = 2.2, 2.6, 2.95 give 0.869, 0.799, 0.755. The supremum is the limit kappa -> 0, (1/2)/(8 sqrt 3/27) = 0.97428. The script's 0.9775 is that
value plus grid error (my grid: 0.97713). The margin is thin but genuine: it does not close as the grid is refined. Actual tetrahedra
with 0 outside have more room (smallest gap in s found: 0.011 near v = 0.516, growing to 0.14 at v = 0.86).

## 6. verify_d3.py
Read line by line. (V1)-(V5) match the text. Subdivisions cover the closed ranges, the end point pi/3 being a ball. `hull` was tested to
contain both end points. Second-order Taylor coefficients on whole subintervals are used correctly near delta = 0. In V4 the monotonicity
directions (kappa up, a(t) down, (1-t) down, j up, mu up, rho^3 down) are all taken the safe way, and the `break` is justified because
the trivial bound is monotone in t. In `crit_lambda0` every sign that moves the bracket is certified.
Harmless looseness: if the comparison `low < 1/Khi` were undecidable the code would take 1/Khi. My version treats that case separately,
and it never occurred.

`cert.py` (6 s) certifies the same inequalities independently, with adaptive bisection in beta, derivatives by power series instead of the
hand-derived H, and Phi from (2.2) instead of (3.3). All pass; worst V4 ratio 0.97713.

## 7. Numerical test of the conjecture
`geo.py`: my own closed-form s and v for any tetrahedron and any position of 0. It agrees with Monte Carlo on 60 tetrahedra to about 1 standard error.
- `test_conj.py`: 1.52 million random tetrahedra with v in the overlap range (generic; near regular; random planes of either sign; flat;
  a facet through or beyond 0). **0 violations.** Smallest gap 3e-8, among the near-regular ones; 0.024 or more in the other families.
- Local minimisation of s at fixed v, at b_0 = 0.341 and 0.368 (`test_conj.py`) and at v = 1.04, 1.39, 1.74, 2.09, 2.23 (`test_local.py`): the best run
  returns the regular tetrahedron at every value (gap about 1e-15; 4e-10 at the last value, not fully converged). Nothing lies below it.
- `cell.py`: direct maximisation of the cell integral over plane distance and arbitrary triangle, for 11 values of kappa from 0.011 to 2.97.
  The maximum always equals 6 Phi_0 to 1e-15, at the regular triangle with b = b_0.
`test_conj.py` was stopped by its time limit after two of its seven values of v in the local stage; `test_local.py` covers other values.

## 8. Priority
Nothing found that proves or disproves Conjecture 1 for n >= 3.
- arXiv:2612.06442 (Jin, Li, Tan, Wang), Cor. 4.5: proves Conjecture 2 and says Conjecture 1 "instead matches the volumes". An apparently earlier version by
  three of the authors is on Zenodo (24578404, 2026-11-27); I read only its abstract. arXiv:2607.14087 cites Tanner but does not treat Conjecture 1.
- Searched: web (two searches with "2026"), arXiv API, hexagonmath.org (Tanner, regular simplex, tetrahedron, spherical cap), Zenodo API,
  zbMATH, and OpenAlex's 48 citing works by title only (many are false links to the same journal volume). The Crossref
  query returned nothing, so Crossref was not covered.
- Not excluded: the classical "moment theorem" literature for polyhedra with few faces (L. Fejes Toth; A. Florian, *Integrale auf konvexen
  Polyedern*, Period. Math. Hung. 1 (1971) 243-278, and Florian's 1993 Handbook chapter). It is the closest ancestor of the Cell Theorem.
  I could not read these texts. The author should cite and check them before claiming novelty.

## 9. Suggested wording fixes (none affects correctness)
1. Lemma 3: when several of the n_k coincide (hemisphere, lune), say that all coinciding constraints are rotated together.
2. Lemma 3, hemisphere with C inside Delta: add the one-line reason that a second hemisphere containing C exists (theta_b < pi/2).
3. Section 6: say that 0.978 is a grid value and that the supremum of the ratio is the limit 0.9743.
4. Any summary must say "dimension three", not "Tanner's Conjecture 1" without qualification.

## 10. Not checked
The planar case and the n >= 4 packing range of the earlier note (only its n = 3 specialisation, Section 7 of PROOF.md, was checked, and it is
correct); correctness of the Arb library; the exploratory remarks on n >= 4 in STATUS.md.
