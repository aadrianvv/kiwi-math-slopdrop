# Referee report on `research/opus-research/sylvester/PROOF.md`

**AI-generated review, not a human peer review.** Reviewed: PROOF.md, verify.py, sanity_mc.py and STATUS.md as they stood on 22 December 2026.

## Verdict

I looked for an error and found none. Every step below was re-derived by hand. The draft's own scope is accurate: the Sylvester–Blaschke conjecture is **not** proved, and several results depend on an October 2026 preprint that neither the draft nor this review has refereed.

| Statement | Verdict | Depends on the preprint (I)? |
|---|---|---|
| Lemma 1 (balls maximise S/L^d) | correct | no |
| Theorem 1 (d = 3, threshold 0.8799) | correct | no |
| Theorem 2 (factor 1.1365) | correct | yes |
| Theorem 3(a), centrally symmetric | correct | yes, applied to the half body K_+ |
| Theorem 3(b), rotation of order ≥ 4 | correct | yes, applied to K* |
| Theorem 3(c), order 3 with an end swap | correct | **no**; the draft understates this |
| Theorem 4 (planar body ⊕ segment) | correct | no |
| Lemma 3 and Theorem 5 (all d) | correct; empty for d ≤ 40 | no |
| Theorem 6 (bodies of revolution, d ≥ 41) | correct | yes, applied to K* |

"Correct" for a dependent statement means that the deduction from (I) is correct.

## The external input

The preprint is [A sharp entropy bound and the simplex inequality for isotropic constants](https://github.com/openai/math/blob/main/preprints/A-sharp-entropy-bound-and-the-simplex-inequality-for-isotropic-constants-October-5-2026/isotropic-simplex.pdf), dated 5 October 2026. I downloaded it and read the statements and introduction only.

> **Theorem 1.1.** For every integer n ≥ 1, every convex body K ⊂ R^n satisfies L_K ≤ (n!)^{1/n} / ((n+1)^{(n+1)/(2n)} √(n+2)), with equality if and only if K is a simplex.

There, a convex body is a compact convex set with nonempty interior, and L_K = (det Σ_K/|K|²)^{1/(2n)} with Σ_K the covariance about the centroid.

* The normalisation is the one in PROOF.md, and the n-th power of the right side is exactly f_n.
* The theorem has no symmetry, smoothness or centring hypothesis. Its uses for K (Theorem 2), K_+ (§5) and K* (§§3, 4, 7) therefore match its hypotheses, since all three are convex bodies.
* Theorems 2 and 3 use only n = 3. Theorem 6 uses n = d.
* The planar case, used in Theorem 4 and §6, is classical (Campi–Colesanti–Gronchi) and does not depend on the preprint.

## What was checked, section by section

**Lemma 1.** I rederived each step.

* The determinant formula, the zonoid volume formula and the Brunn–Minkowski step for rotation averages hold. The average of a uniform law on a body star-shaped about 0 is a mixture of uniform laws on balls, with E R² = d+2.
* Minkowski's first inequality is used in the right direction.
* Blaschke–Petkantschin gives the weight ∫ v² over (B∩H)^d. In terms of the section radius (1−p²)^{1/2} this is (1−p²)^{(d−1)+d(d−1)/2} = (1−p²)^{(d−1)(d+2)/2}, as stated.
* dΦ/ds = (C/2)∫g(t)t²·W(Rt)/(Rt)dt, and W(y)/y is twice the mean of a nonincreasing function on [0,y]. So Φ is concave on all of (0,∞), including radii larger than that of B, which is needed.

Numerically, the second differences of Φ are negative for d = 2, 3, 5, 9. For d = 1 they are zero up to rounding where Φ is linear.

`lemma1_mc.py` computes [S(K)/L_K^d]/[S(B)/L_B^d] for the bodies below. The standard error is at most 0.0009 for d = 3. The ratio is affine invariant, so thin affine images need no separate test.

| d = 3 body | ratio |
|---|---|
| ball | 0.9996 |
| ball truncated at height 0.9 | 0.9992 |
| perturbed ellipsoids | 0.9983, 0.9991 |
| cylinder, double cone | 0.986, 0.986 |
| half ball | 0.979 |
| cube, octahedron | 0.975, 0.975 |
| thin ball cap | 0.961 |
| hull of a ball and a far point | 0.959 |
| triangular bipyramid | 0.934 |
| cone | 0.931 |
| tetrahedron | 0.879 (c_3 = 0.87993) |

Balls, cubes and simplices in d = 1, 2, 4, 6 also satisfy the bound within sampling error.

**Theorems 1, 2, 4.** These follow at once. The constants were recomputed independently: c_3 = 0.8799317, prism ratio 0.8281733.

**§2, reduction by symmetry.** The table is complete for rotation groups whose elements have order at most 3. I also generated every group G = H ∪ −(G'∖H) by computer (class signatures only). Exactly the C6 row, and D4 with H cyclic of order 4 (already excluded by (b)), fall outside T_d. The converse is also right.

**Lemma 2.** This was the point most open to misreading. The section replacement is **not** claimed to be monotone for S. It is used only for the isotropic constant, where the comparison is exact: volume and axial variance are unchanged, and the horizontal variance is an A-weighted average of the section variances. Convexity of K* is needed, because (I) is applied to it. It holds because A^{1/2} is concave and 0 ∈ Δ_0. S enters only at the end, through Theorem 1.

**§4, n even.** The vertex movement is correct: the ends are finite, the ears are disjoint, and det Cov is a convex quadratic in s. The result is already published as Meckes, [On symmetric versions of Sylvester's problem](https://arxiv.org/abs/math/0305411), Corollary 2.10(1).

**§4, n odd.**

* The moment of the triangle, both mean bounds on the cap and the discriminant condition (1) are correct.
* The condition was rechecked for odd n from 5 to 399: n = 5 gives 0.87673 < 0.88819.
* The analytic tail for n ≥ 9, including the constants 0.3098 and 0.3821, was rechecked by a Sturm count.
* Over 4000 random polygons for each order, the largest L²/f_2 was 0.841, 0.830 and 0.828 for n = 5, 7, 9. The needed bound is 0.8799, so the thin margin at n = 5 comes from the estimate, not from the truth.

**§5, centrally symmetric.**

* The second-moment matrix of K_+ is I. Its centroid is ∇h(θ), which at a minimum over the sphere is rθ, so det Cov(K_+) = 1−r². This gives (2).
* The bounds r ≤ (3/8)E R, E R² = 5, E R^{−3} = (4π/3)/|K| and R ≥ √3 are all correct.
* The quintic has exactly one real root, about 1.7281 < 1.732 < √3 (exact Sturm count).
* The final value is 0.87538306, against 0.8799. The gap of 0.0045 is thin but far above rounding, and the inputs are exact rationals.
* The halving inequality was also tested by simulation on the cube, octahedron and ball.

**§6, order 3 with an even profile.**

* The layer-cake identities, the decomposition of concave nonincreasing functions, Minkowski's inequality and the three integrals (redone symbolically) are correct.
* The curve inequality 1.02α+κ < 2.024 was re-proved without interval subdivision. Cubing it gives a polynomial inequality in τ, settled by Sturm counts.
* 3J < 1.1062 and the ratio 0.87103 are confirmed.

**§7, all dimensions.**

* The variance formula for Q (including the third-moment cross term), the bound 12q, the Hölder step, formula (3) and the constant 3.11 (true value 3.1032) are correct.
* The formula for q_k, the Stirling step and the induction are correct. I also checked q_k < stated bound < κ_{d+1} directly for d = 41,…,1500.

**verify.py.** Each assertion tests the inequality the proof needs. Comparisons of flint balls succeed only when certain, the subdivision covers all of [0,1], and the root test treats possibly real roots correctly. It is rigorous up to the correctness of flint. The remaining facts are hand estimates in the text, which I checked separately.

## Requested changes (none affects correctness)

1. **§§0 and 6: case (c) is unconditional.** Section 6 uses only the first inequality of Lemma 2 with λ = 1, which rests on the classical planar bound. It never uses (I). Theorem 3 and STATUS.md should say that only (a) and (b) are conditional.
2. **§4, n even:** cite Meckes, Corollary 2.10(1), instead of presenting the bound as new.
3. **Theorem 5:** say that it is empty for d ≤ 40. Balls themselves satisfy its hypothesis only from d = 171 on.
4. **verify.py:** the docstring refers to STATUS.md instead of PROOF.md, and a comment says 2.022 where the code and text use 2.024. The assertions vanish under `python -O`, so that flag must not be used.

## A possible strengthening (not proved)

Case (b) needs (I) only for bodies K* with homothetic triangular sections, and not sharply: L_{K*}³ ≤ 1.013 f_3 would be enough. This is a one-dimensional inequality for a concave profile r. In 20,000 random nonincreasing profiles the maximum was attained at the linear profile, that is, the tetrahedron. I tried three convex-hull relaxations. All were too weak, losing 34% to 60% in the squared quantity where about 2.6% is available. A proof would make (b) unconditional and leave only (a) dependent on the preprint.

## Priority

I searched the web and arXiv in December 2026, and read or searched the text of Meckes, Kipp, Ambrus–Böröczky and Marckert–Morin.

* I found no earlier version of Lemma 1, Theorems 1–3, 5 or 6, and no published partial result for S in R³ of this type.
* The planar bounds are known: the general one from Campi–Colesanti–Gronchi, the symmetric one from Meckes.
* The link between Sylvester's problem and the isotropic constant is classical. Second moments give the upper bound used in §7 (Kingman, Milman–Pajor).
* In d = 1, Lemma 1 is the known sharp bound of the mean difference by the standard deviation.
* Lemma 1 is short and natural, so an unnoticed earlier source is possible. This search does not establish novelty.

## Not checked

* The proof of the preprint's Theorem 1.1.
* The proofs of cited classical facts: Buchta–Reitzner's 13/720 − π²/15015, Kingman's 9/715, and the planar theorem. The first two agree with the simulations.
* The claims in STATUS.md about failed approaches, and the other repository notes it mentions.

## Rerun

Python with numpy, scipy, sympy and python-flint. From this folder:

    python ../sylvester/verify.py   # under 1 s, ends with ALL CHECKS PASSED
    python check.py                 # about 15 s, ends with ALL CHECKS PASSED
    python lemma1_mc.py             # about 40 s, floating point; every Q <= 1 within about 2 standard errors

Part A of `check.py` is rigorous (exact Sturm counts and ball arithmetic). Part B and `lemma1_mc.py` are floating-point tests. In Part B, the two printed values on each halving line differ by up to about 0.01, because the minimising direction is estimated from a subsample.
