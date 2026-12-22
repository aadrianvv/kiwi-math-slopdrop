# Referee report on `research/opus-research/sylvester-uncond/PROOF.md`

**AI-generated review, not a human peer review.** Reviewed: PROOF.md (md5 d58e48e2…), STATUS.md, verify.py and sanity.py as they stood on 22 December 2026.

## Verdict

I rederived every step of the new parts by hand and attacked the inequalities numerically. I found no error and no gap. No step uses a 2026 preprint.

| Statement | Verdict |
|---|---|
| Theorem 1 (S(K) < S(Δ) in cases (a), (b), (c)) | **correct** |
| Theorem 2(i), L_K³ ≤ 3/104 for K = −K | **correct** |
| Theorem 2(ii), L_K³ ≤ f_3 for a rotation of order ≥ 3, and ≤ 0.8799 f_3 for order ≥ 4 | **correct** |
| Theorem 2(iii) and Proposition 2, homothetic sections, J ≤ 243/2000 | **correct**, sharp |
| Corollary, S(K) < 1.1365 S(Δ) for a rotation of order 3 | **correct** |
| Theorem 3, bodies of revolution, d ≥ 46 | **correct** |

One fix is needed outside the mathematics. The remark on priority in §9 should cite a preprint of 30 November 2026 that announces, without a written proof, a better constant than 3/104 (see Priority). The Sylvester–Blaschke conjecture remains open, as the draft says.

## 1. Section 3: J ≤ 243/2000

**Formula (2) and Step 0.** Correct. The limit is taken locally uniformly on (0,1) with 0 ≤ r ≤ 1. That is enough for all four integrals by dominated convergence, and a ≥ 1/3 rules out a degenerate limit.

**Step 1.** Correct.

* The level sets [α,β] have α convex and β concave, so the width w is concave and nonincreasing. The region under r̃ is therefore convex.
* a and b depend only on w.
* v = E[w²]/12 + Var(midpoint). Nestedness bounds the difference of two midpoints by half the difference of the widths, with equality for r̃. So v can only increase.

**Step 2.** This is the critical step, and it is correct.

* *Finitely many kinks are not needed.* The argument uses the measure μ = −r'' and only two disjoint sets of positive μ-mass. It covers smooth and arbitrary concave profiles.
* *Case A.* The factor r ± 2tκ is concave because its second derivative is at most 0 as a measure. It is nonnegative in both subcases. κ ≠ 0 gives H ≠ 0, because r > 0 on [0,h).
* *Case B, implicit function theorem.* If no κ of Case A exists, the kernel of 𝓛 is one-dimensional, so 𝓛 maps the 4-dimensional E onto R³. Ψ is C¹ with derivative 2𝓛 at 0, so the curve κ_t exists, and κ_t(h) < 0.
* *Case B, r²+H.* It is the square of r+κ on [0,h_1] and 0 afterwards, which is an admissible profile on a shorter interval.
* *Case B, r²−H.* On [0,h_1] it is the product of ((√2−1)r−κ) and ((√2+1)r+κ), both concave and nonnegative. On [h_1,h] its root is √2r. At h_1 the root differs from √2r by O((h_1−z)²), because r(h_1) > 0 and r+κ vanishes there to first order. So its left derivative is √2r'(h_1−) ≥ √2r'(h_1+), and the root is concave across the junction.
* The two perturbed profiles keep a and v, and their values of b average to b+∫H² > b. Either may fail to be monotone. This does not matter, because r is a maximiser over all of 𝒞.

I also carried out Case B numerically on up to 200 random three-piece profiles, solving for κ_t by Newton iteration. The moments agree to 1e-12, both profiles are concave, h_1 < h, and the mean of b increases.

**Step 3.** Correct. The parameters V, m, g, p, q ≥ 0 describe every nonincreasing profile with at most one kink, and Q ≥ 0 is exactly J ≤ 243/2000 (multiply by a⁶ > 0). I recomputed Q from closed-form segment moments in the values of r, without the author's integration routine. It has 877 monomials, all with positive coefficients, the smallest being 1/600.

**Optional strengthening: the equality case.** J(r) = 243/2000 only if r is linear and vanishes at one end.

* Q contains monomials in {V,p} only, in {V,q} only, and in {g,p,q} only. So Q = 0 forces V = 0 and one of g, p, q = 0. This settles nonincreasing maximisers, to which Step 2 applies.
* For a general maximiser, equality in Step 1 forces one of α, β to be constant.

So equality in L_K³ ≤ L_T² f_3/f_2 holds exactly for cones over T.

## 2. From homothetic sections to Theorem 2(ii) and case (b)

Correct. The quantity compared is the covariance determinant, never S.

* K and K* have the same area function, hence the same volume and the same axial variance.
* A rotation of order ≥ 3 makes each section covariance a multiple L²(K_z)A(z) of I_2 and removes the mixed terms.
* So the horizontal variance is an A-weighted average, and L_K³ ≤ λL_{K*}³.
* K* is convex because A^{1/2} is concave and 0 ∈ Δ_0.

S enters only at the end, through Lemma 1. Bodies of revolution are the case n = 5, since every section is a disc. The planar bounds for n ≥ 4 (Lemma 4 and inequality (3)) were refereed earlier. I rederived them and rechecked (3) for every odd n from 5 to 999. The largest ratio of the two sides is 0.9871, at n = 5.

## 3. Section 6: symmetric bodies

**Ball's theorem.** The statement needed is: for an even log-concave f on R^n with 0 < ∫f < ∞ and p ≥ 1, x ↦ (∫_0^∞ f(rx)r^{p−1}dr)^{−1/p} is a norm. It is quoted in this form as Theorem 6 of [Kim–Yaskin–Zvavitch](https://arxiv.org/abs/1006.1546), with reference to Ball. The draft uses n = 2, p = 2 and f = G. G is even because K = −K, and concave on its convex support, hence log-concave. The hypotheses hold.

**Planar bound.** [Meckes](https://arxiv.org/abs/math/0305411), Corollary 2.10(1): L_K ≤ 12^{−1/2} for planar symmetric K, in the same normalisation. The proof in the draft is also complete.

**Lemma 5.** Correct. The identities ∫G = 𝒱, ∫Gyyᵀ = 𝒱I_2, G(0) = 2M and |N| = 𝒱/G(0) hold. So does the constant 9/5 = 36/20. The one-crossing step is right: T ≥ τ, so q−ℓ is concave on [0,τ], vanishes at 0, and is negative afterwards. The octahedron gives equality.

**Case M ≤ 13/5.** Correct. The marginals are even and nonincreasing, so K contains the ball of radius √3. Taking the trace of Cov(K) = I gives Eρ⁵ = 5Eρ³. The chord bound at the two end points suffices by convexity of t ↦ t^{5/3}. An exact Sturm count also confirms it on the whole interval.

**Conclusion.** The cases give |K| ≥ 34.7482 and |K| ≥ 104/3 = 34.6667. So L_K³ ≤ 3/104 = 0.860026 f_3, below the threshold 0.8799 f_3. The method is nearly exhausted: with the best cut M = 2.6044 it gives |K| ≥ 34.7248.

## 4. Section 7: bodies of revolution

Correct. I rederived the formula for L_K^{2d}, v ≤ (7/4)a²/R^{2k}, f_k/f_{k+1} < e(k+2)/(k+1) and the induction step. The stated bound is below κ_{d+1} for d = 46,…,1499 and fails at d = 45. Using exact Gamma factors instead of Stirling does not improve 46. Random profiles gave at most 0.952 for vR^{2k}/a², so the constant 7/4 is generous.

## 5. verify.py

It reruns with the expected output in about one second. Each assertion is the inequality the text needs, and comparisons of flint balls succeed only when certain. The facts it does not test are hand estimates, which I checked. Two comments have stale labels: "Proposition 5, step 3" should be Proposition 2, and "Theorem 5: bodies of revolution" should be Theorem 3.

## 6. Attempts to break the theorems (floating point)

| Test | Result | Bound |
|---|---|---|
| J, 40 ascents over concave profiles with 8 free kinks, zero or positive at either end | all converge to 0.12150 | 0.1215 |
| J, 100,000 random 24-piece profiles | 0.121500 | 0.1215 |
| \|K\|/(40M/3), 24 descents from the octahedron, cube, perturbations and random symmetric polytopes | minimum 1.000000 | ≥ 1 |
| \|K\| with Cov = I, 24 such descents | minimum 41.5692, the cube | ≥ 34.6667 |
| Steps inside Lemma 5 for 60 symmetric polytopes | N convex, both inequalities hold | |

The second-last line agrees with the conjecture that the cube is extremal, which the draft does not claim.

Simulated S(K)/S(Δ), with standard error about 0.002:

| Body | S(K)/S(Δ) | Covered by |
|---|---|---|
| octahedron | 0.783 | Theorem 1 |
| cube | 0.796 | Theorem 1 |
| triangular bipyramid | 0.864 | Theorem 1 |
| cone | 0.875 | Theorem 1 |
| triangular prism | 0.884 | Theorem 1 |
| pentagonal pyramid | 0.889 | Theorem 1 |
| square pyramid | 0.906 | Theorem 1 |
| triangular frustum, ratio 0.3 | 0.969 | only the Corollary |

## 7. Priority

* **Symmetric bound.** Kipp and Milman, [A simple proof of the slicing theorem via Gaussian transport](https://arxiv.org/abs/2611.41211) (30 November 2026), prove L_K ≤ e^{−1.07044} for symmetric K in every dimension. For d = 3 this is L_K³ ≤ 0.0403, weaker than 3/104 = 0.02885 and above f_3, so it does not give Theorem 1(a).
* **Their Section 5 announces more**, without details and after numerical optimisation: exponents 1.22251 and 1.22825. These would give L_K³ ≤ 0.0255 and 0.0251, better than 3/104, and either would imply case (a), which needs an exponent of at least 1.1744. PROOF.md should cite this and say that 3/104 is a self-contained explicit bound, not the best announced one.
* **Homothetic sections.** I found no earlier version of Proposition 2 or Theorem 2(ii)–(iii). I searched the web and arXiv, and searched the text of Meckes, Kipp ([2407.01353](https://arxiv.org/abs/2407.01353), [2411.08722](https://arxiv.org/abs/2411.08722)) and Meyer–Reisner ([1512.02927](https://arxiv.org/abs/1512.02927)). As the draft says, the bounds L_K³ ≤ f_3 also follow from the October 2026 preprint if that is correct.
* **Lemma 5.** I found no earlier source.
* I did not search the full text of Campi–Colesanti–Gronchi, Saroglou, Rademacher or Ball. This search does not establish novelty.

## 8. Requested changes (none affects correctness)

1. §9 and §0: cite Kipp–Milman as described above.
2. verify.py: correct the two labels.
3. Optional: add the equality case of Proposition 2.

## 9. Not checked

* The proofs of cited classical facts: S(Δ) and S(ball) for d = 3, the planar bound L_B² ≤ f_2, and Ball's theorem.
* Ball's original paper. I read the statement in a secondary source.
* Lemma 1, the symmetry table, §5 and the lemma behind κ_m were refereed in [../sylvester-review/REPORT.md](../sylvester-review/REPORT.md). I reread §2 and §5 and found nothing wrong. For Lemma 1 and κ_m I rely on that report.
* The 2026 preprints mentioned here. I did not referee them.

## 10. Rerun

Python with numpy (2.0 or later), scipy, sympy and python-flint; from this folder; not with `-O`:

    python ../sylvester-uncond/verify.py   # 1 s, ends with ALL CHECKS PASSED
    python check.py A                      # 3 s, ends with PART A PASSED
    python check.py B                      # about 100 s, ends with PART B PASSED

Part A is exact or uses ball arithmetic, except the printed "best |K| from the method". Its key lines:

    A1 Q: 877 monomials, smallest coefficient 1/600  degree 30
    A2 |K| >= [34.748203 +/- 7.74e-8] (M<=13/5); [34.666667 +/- 3.34e-7] (M>=13/5)
       (3/104)/f3 = [0.8600261452 +/- 7.78e-12]  c3 = [0.8799316802 +/- 3.32e-11]  1/c3 = [1.1364519 +/- 3.40e-8]
    A3 stated bound works for 46 <= d < 1500 and fails at 45; with exact Gamma factors the same argument works from d = 46

Part B is floating point with a fixed seed and is not part of any proof.
