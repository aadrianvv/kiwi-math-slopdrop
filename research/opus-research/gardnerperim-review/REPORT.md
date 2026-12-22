# Referee report on `gardnerperim/PROOF.md` (Gardner, *Geometric Tomography*, Problem 7.6)

AI-generated referee report, 22 December 2026. Not peer reviewed. Refers to PROOF.md with md5 4436c84dc78d365de1c3181d8d3a7bc2.

## Verdict: CORRECT, as far as I can determine

I rederived Sections 1-8 line by line, looking for an error, and found no gap. Only cosmetic remarks are listed at the end.
Independent numerics support it twice: (a) the full mode-4 operator, without the 2x2 reduction, changes sign where Section 7 predicts;
(b) a concrete numerical pair of different convex bodies was found, with section perimeters equal to about 1.5e-13 (relative) and converging under refinement.
The numerics are floating point, so they are evidence and not a proof. A human expert should still read Sections 2, 6 and 7 before any public claim.

## 1. Statement
- Yaskin's and Ryabogin-Yaskin's papers (arXiv 1201.0544, Question 1.1) quote [G, Prob. 7.6, p. 289]: K, L origin-symmetric convex in R^3, equal perimeters of K∩H and L∩H for
  every 2-dimensional subspace H; is K = L? This is the statement disproved. I read the second paper and Gardner's update v3, not the book itself.
- F(rho) is the length of the boundary of A K[rho] ∩ A(nu^perp), and nu^perp -> A(nu^perp) is a bijection of central planes. So F(rho+f)=F(rho-f) says exactly what is needed.
- f is even, small in H^10 ⊂ C^8, so rho±f are positive, C^2-close to rho_theta, and give convex origin-symmetric bodies with positive curvature. f != 0 makes them different.

## 2. The key logical step (Section 4)
- Map: G(theta,f) = [F(rho_theta+f)-F(rho_theta-f)]/2, from X_n ⊂ H^10 to Y_n ⊂ H^10.5. f=0 is a trivial branch, the linearisation is L_theta=DF(rho_theta), Fredholm of index 0.
- A kernel alone would not suffice, and the proof does not use one. It uses parity -1: both end operators invertible, and the determinants on the finite-dimensional bundle E_theta have opposite sign.
  Lyapunov-Schmidt reduces G=0 to gamma_theta(e)=0 in dim V dimensions. With no nonzero small zeros, the Brouwer degree on a small ball would be constant in theta, but it is +1 at one end and -1 at the other
  (relative orientation). This is Krasnoselskii's theorem in the Fitzpatrick-Pejsachowicz form. No transversality, simple kernel or properness is needed. The proof given is complete.
- The solutions have f_i != 0 at a definite theta_i, with f_i -> 0. They are not rotations by a symmetry of rho_theta. If f contains only modes 4,12,20,..., then rho-f is rho+f turned by 45 degrees:
  the two bodies differ but may be congruent. That already answers "K = L?" negatively; Theorem 2 removes the congruence.
- Prop. 4.2 (product argument): sigma_n = p_0 prod_j p_{jn}. If all sigma_n = 1, then n > M gives p_0 = 1 and descending induction gives p_n = 1 for all n in 4N, contradicting p_4 = -1. Correct.
  M is uniform in theta, and modes cannot interfere, because the argument only needs some n with sigma_n = -1.
- Section 5: genericity in a (analyticity from a=1, where the operator is the Funk transform) and then in theta gives invertible ends in all modes. Correct.

## 3. Section 6 (2x2 reduction)
Rederived: formulas (1.2), (6.1), (6.2); block-triangular structure at tau=1/sqrt2; injectivity of the lower block (Abel equation, T_4=1 on the diagonal); surjectivity of the upper block through the transpose;
the kernel at B=1 (v^2u''-3vu'+15u/4=0, exponents 3/2 and 5/2, so dim N=2 and g in span{1/(1-Y), Y/(1-Y)^2}); constancy of dim N along the weight path; cokernel dimension 2 from index 0.
W and the functionals l_i are independent of theta because q_theta=1 for t>tau, and l_i kills W by the symmetry of k_0. So parity = sign(D_alpha D_beta) with a continuous basis of N_theta. Correct.

## 4. Section 7 (a -> infinity)
Rederived: normal form (7.2) and (7.3); the resolvent l of k (complete monotonicity, jump of 1/(P k^), signs, both decay rates); Lemmas 7.2, 7.3; formula (7.7), whose bracket is n(n-1)/((n+1)(n+2)); Psi_0'(0)=0.
- Lemma 7.4: both contractions hold uniformly in (theta, eps); the bound (7.6) is C y^{-2} at infinity. The condition eps*zeta <= C turns the perturbation C eps/zeta into C/zeta^2.
- Lemma 7.5: with the restart at Y_2=zeta/4, |V|<=C zeta^-2 and |V(zeta,y)-V(zeta,0)|<=C zeta^-3 y on both subranges. This gives (7.8) uniformly up to zeta=Z~1/eps. Correct.
- Lemma 7.6: the ODE k^h^''-6k^'h^'+k^''h^=0 and the Gronwall step (k^' ~ log, k^'' ~ 1/P) are correct.
- 7.6: kappa_0(0,0)=(2+12 theta)-8=12 theta-6 confirmed. After column and row reduction E_22 = eps^2(12theta-6+o(1)); the competing terms are E_12E_21=O(eps^4 log^2) and the corner Q_2, O(eps^4 log^3). Uniform in theta.
  The relative size eps^2 of the second eigenvalue is therefore safely resolved.

## 5. Section 2
- Lemma 2.1: correct (sum over l converges: 1+3/2-6 < -1).
- Lemma 2.2: standard (Guillemin; Quinto 1980). For even functions the double fibration has no other conjugate contributions; the principal symbol is the positive even weight at the conormal point; index 0 by homotopy.
- Prop. 2.3: ten derivatives cost no loss after one integration by parts along the circle; at most two derivatives of rho enter the top-order weight; all other factors are continuous. F is C^1 from H^10 to H^10.5. Correct.

## 6. Section 8 and known theorems
- Theorem 2: the symmetry-group argument (Montgomery-Zippin, order count 4n, finite normaliser of D_nh) is correct.
- Howard-Nazarov-Ryabogin-Zvavitch, as reported in Gardner's update: uniqueness among star bodies of revolution with C^1 radial function. Here neither body is a body of revolution (f is not in mode 0). No conflict.
- Yaskin: polytopes only. Ball: the pairs lie near long bodies with a special equatorial zone. No conflict.

## 7. Independent numerics (own code, 80-bit arithmetic; no code shared with the author)
**Full operator on the family of the proof** (`family.py`, `family2.py`): q = 1-theta t^4 exp(-(t/0.3)^4), signed smallest singular value of the truncated mode-4 matrix of R^{-1}T_B.
Linear in theta, with zero at theta = 0.85 (a=20), 0.634 (a=28), 0.554 (a=40); the prediction is 1/2 as a -> infinity. The a=28 and a=40 values agree to 4 or more digits between two truncations.
For theta=0 (ellipsoids) the sign stays positive at every converged computation, as STATUS.md says.

**A crossing at small elongation.** For the gauge q(t) with q+q'' = const*(0.02+t^28), q(0)=1, the mode-4 operator is singular at a = 1.60322979. There sigma_min changes sign with slope -1.2e-3,
the next singular value is 1.2e-2, and sigma_min stays below 1e-19 between truncations 70 and 90.

**A numerical pair** (`pair_solve.py`, `pair.txt`, `verify_pair.py`). Newton for F(rho(1+g))=F(rho(1-g)), g in modes 4,12,20,28, amplitude fixed, a free:

| degrees per mode | a | max rel. perimeter difference, 300 random planes | same g, a changed by 0.01 |
|---|---|---|---|
| 40 | 1.602872955 | 3.3e-11 | |
| 55 | 1.602881133 | 1.5e-12 | 1.0e-5 |
| 70 | 1.602881461 | 1.6e-13 | |

Here max|g| = 3.1e-3, so the radial functions differ by up to 0.6 percent, and all sections have positive curvature (min q+q'' = 0.028). The residual falls with refinement and is 7 orders below the value at a nearby a.
`verify_pair.py` recomputes the perimeters from the 3-D curves in double precision, without any formula of the paper: 1.5e-12 over 200 random planes.
At amplitude 5 times larger the equation is still solved (7e-12), but those bodies are not convex.
This pair is congruent (45-degree turn), so it supports Theorem 1; I did not compute a non-congruent pair.

## 8. Priority (searched 22 December 2026)
- Web searches, arXiv API, Zenodo API, hexagonmath.org search and API: no earlier solution found.
- Gardner's update v3, p. 12: "The problem as stated, in all its versions, is still open."
- Closest recent items, neither overlapping: Zenodo 25369771 (Diaz, 18 Dec 2026: section-perimeter radial body need not be convex); Zenodo 23383408 (Ferudun, Oct 2026: maximal-perimeter sections near the ball).
- Not reached: the unpublished Howard-Nazarov-Ryabogin-Zvavitch preprint, MathSciNet, zbMATH, subscription journals.

## Remarks for the author (none affects correctness)
1. Say explicitly after Theorem 1 that the pair may consist of congruent copies, and that Theorem 2 is what excludes this.
2. Section 4: state that V is chosen inside Y_n and that dim V is the same at all theta.
3. Lemma 7.4: "Psi_n smooth on [0,Y_1]" needs Y_1 < Z, i.e. eps_0 small depending on Y_1; the order of choice (Y_1 first, then eps_0) appears only later.
4. "local uniqueness near a generic body" refers to repo notes that I did not review; it is not used in the proof.
5. The body in Section 7 above gives a crossing at a = 1.60 with well separated singular values. It is a far better illustration than aspect 13, and a good starting point for a computer-assisted explicit proof.

## Not checked
Gardner's book itself; the original texts of Guillemin, Quinto, Fitzpatrick-Pejsachowicz (used from general knowledge); `check_galerkin.py` was read, not run (`check_sign.py` was run and reproduces the stated values).

## Files
`lin.py`, `scan.py` (linear operator), `family.py`, `family2.py`, `pair.py`, `pair_solve.py` (run: `python pair_solve.py 14 .02 1.603229791707696 .002`, 4 min), `pair.txt`, `verify_pair.py` (seconds).
