# Uniqueness of the body of maximal affine surface area — STATUS

*AI-generated research draft, not peer reviewed.*

**Verdict: NOT SOLVED for general containers in any dimension d ≥ 4, for both problems.** No proof and no counterexample was found.

- Problem 1: [Conjecture 9 (Bárány)](https://real.mtak.hu/86263/), p. 130 of Böröczky's survey.
- Problem 2: [Sheng–Trudinger–Wang](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf), Remark (3): is ∂U the maximiser if U is uniformly convex with affine mean curvature ≥ 0? The remark was read in the PDF.

Notation: d = n is the ambient dimension, N = n−1, β = 1/(n+1), p = n/(n+1).

## 1. What the earlier drafts prove
- **Dimension 3, UNIQUENESS-3D.md (uniqueness part).** I rederived formula (4) and agree: in (section normal, height) coordinates the second fundamental form is diagonal, and the integrand D^{3/4}(−h_ss)^{1/4} is concave of degree 1. I read the width and translation rigidity and found no error. I did not check the stability exponent 8.
- **General degree.** Matching over a k-dimensional base gives the integrand det(A)^p det(−D²_y h)^β, of degree (n(n−k−1)+k)/(n+1). For k = 1 this is (n−1)²/(n+1), which is 1 only at n = 3. It is below 1 for k = n−1 (graphs), but then the two projections must be affinely equivalent.
- **affine-mean-curvature-three/PROOF.md.** Same mechanism for Problem 2 in dimension 3. I read it and found no error, but did not referee it line by line.
- **Correction to the scouting list.** affine-mean-curvature-three/REVOLUTION.md already claims both problems, in every dimension, when the container is an affine image of a body of revolution. It uses graphs over the round projection. I read most of it and did not referee it. So the one-variable search among bodies of revolution suggested in the task cannot give a counterexample if that draft is right.

## 2. Proved here
**PROOF.md:** for every n ≥ 3, Ω is not even quasi-concave under Minkowski addition, for smooth bodies arbitrarily close to the ball. So no power of Ω is concave under it.

## 3. Second variation (derived by hand, not written as a full proof)
Let h be the affine metric, S the affine shape operator, and f the affine-normal component of a variation supported where the affine mean curvature vanishes. Then

  Ω″ = −((N+1)/(N+2)) ∫ [ (Δf)²/(N+2) − S(∇f,∇f) + |S|² f² ] dω.

- `check_second_variation.py` confirms this on SO(k)×SO(n−k)-invariant hypersurfaces against direct differentiation, to about 55 digits, for (n,k) = (3,1), (4,1), (4,2), (5,2), (6,3), (9,4).
- Formulas of this type go back to Calabi (1982), who, according to surveys found in the search, proved Ω″ ≤ 0 for surfaces in R³. His paper was not opened.
- Adding Bochner's identity and the identity 2∫⟨∇²f, K(∇f)⟩ = (N/2)∫S(∇f,∇f) (K = difference tensor) makes the integrand a pointwise nonnegative form exactly when N ≤ 2. For N ≥ 3 no combination of these identities does. This is an obstruction to the method, not a counterexample.
- If the support lies in a region that is a graph in one direction, Ω″ ≤ 0 follows from concavity of det^β. So an unstable region must have a normal image contained in no open hemisphere.

**Unproved claim that would be the natural next step:** Ω″ ≤ 0 for every variation supported in {H = 0}, in all dimensions. Even with it, one would still need a passage from local to global (for example a mountain-pass argument for nonsmooth obstacles).

## 4. Numerics (floating point, exploratory only)
- **Conjugate points.** `run_conjugate_scan.py` integrates the Euler–Lagrange equation for bodies |z| ≤ r(|y|), y ∈ R^k, from random initial data, and looks for a clamped variation with Ω″ = 0. These hypersurfaces are not graphs near |y|,|z| > 0. Cases (n,k) = (6,3), (8,4), (16,8), (40,20), (10,2), (10,8), (30,3), (30,27), with modes (0,0), (1,1), (1,0), (0,1), (2,0), (0,2), (2,2); also (4,2) with four of these modes. **No conjugate point was found.** The detector does fire when the form is artificially perturbed (`bump` ≥ 5 for (4,2)). Many trajectories hit the step limit, so coverage is incomplete.
- **Many starts.** `multistart_check.py` maximises Ω over the same symmetric class (n,k) = (4,2), (5,2), (8,4), (12,4), in 16 random polygonal containers, 8 starts each. In each container the well-converged runs agree to about 2e-6 or better in log Ω. The remaining lower stops have a radius of curvature near zero somewhere (log R about −5 to −25, once about −2 to −3 with poor stationarity). I read these as artefacts of the variable log R, because the true derivative there is +∞, but did not check each one. One 36-point grid only; non-symmetric competitors were not tested.
- So the evidence favours uniqueness. No symmetry breaking was seen in the linearised modes.

## 5. Dead ends
1. **Minkowski addition:** PROOF.md.
2. **Blaschke addition:** Ω^{(n+1)/n} is concave there (infimum of functionals linear in the surface area measure), but a Blaschke combination of two bodies in K need not lie in K, and no gauge that repairs this was found.
3. **Coordinatewise geometric means C₀^{1−t}C₁^t** (unconditional bodies). These stay inside K, and at matched normals the integrand is log-concave in t. But integrating over matched normals uses Hölder in the wrong direction. Averaging log-radial graphs instead loses a rank-one term in the Hessian.
4. **Matching section heights by a nonlinear map** (as in proofs of Brunn–Minkowski): the curvature factor h′s″−h″s′ is not concave unless the profiles have parallel tangents at matched points.
5. **Radial graphs:** in the second variation the terms in f² and |∇f|² both have the bad sign.
6. **Large n:** for bodies with a fixed number k of non-round variables, a heuristic expansion shows the concave curvature term dominating by a factor n. This suggests high dimension is not where uniqueness fails.

## 6. Literature searched
General web search; web search restricted to hexagonmath.org and zenodo.org; Zenodo and Crossref APIs; zbMATH Open; OpenAlex list of papers citing Sheng–Trudinger–Wang; the 60 newest arXiv results for "affine surface area" (to November 2026; titles only, three abstracts). No solution of either problem was found. arXiv:2402.16130 (2024) says, as quoted by the search tool, that the maximal body is not determined in dimension ≥ 3. Three narrower arXiv queries returned nothing usable. hexagonmath.org's own search page was not queried.

## Files
PROOF.md; check_second_variation.py; conjugate_scan.py, run_conjugate_scan.py, conjugate_scan.log; multistart_product.py, multistart_check.py, multistart_check.log. Run with Python, numpy, scipy, mpmath. The scans take minutes.
