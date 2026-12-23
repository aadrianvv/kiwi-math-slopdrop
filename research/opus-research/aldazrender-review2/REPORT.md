# Second referee report on `aldazrender/PROOF.md`

*AI-generated review of an AI-generated draft; not a journal peer review.*
Sections 1-6 were written before opening the first referee's folder or the section "Remarks added after the review" of PROOF.md.

## 1. Verdict

**Correct. No gap found.** I rederived every displayed identity and estimate by hand. The remarks in section 4 are presentational or about scope; none is needed for the proof to stand.

| normal form | where treated | verdict |
|---|---|---|
| A, l=0: parabola (d=2, m=1), elliptic paraboloid (m=d-1≥2) | §§1-6 with ζ=0, κ=0 | correct |
| A, l≥1: parabolic cylinder (m=1), paraboloid with flat directions, also with a linear term tilted in the null space | §§1-6 | correct |
| B, m=1: slab (d≥2; strip for d=2) | §7, p=1 | correct |
| B, 2≤m<d: ellipsoidal cylinder | §7, l≥1 | correct |
| B, m=d: ellipsoid (ellipse for d=2) | §7, l=0, λ=0 | correct; recovers Khavinson-Shapiro |
| C: q homogeneous (x_1², a subspace, a point) | §8 | correct; quotes Theorem 3 of the source (replacement in 4.1) |
| D: no real zeros | §8 | correct, by x -> ix from B |
| growth estimate (Prop. 4, Lemma 5, Prop. 6, Prop. 9) | §§3-5 | correct: C_A^(N+1), no factorial left |

## 2. Source and completeness of the normal forms

arXiv:2404.16735v2 (PDF read in full; printed as Results Math. 81, article 33, doi 10.1007/s00025-025-02592-2). Definition 1, Theorem 2 and the question are quoted correctly in PROOF.md:
"The question whether a version of Theorem 2 holds without any assumptions on the order of f, is both open and interesting."
Theorem 2 concludes: "there is a harmonic entire function of order bounded by ρ, which coincides with f on {q=0}" for ρ<1-β/2.

Definition 1 has a diagonal quadratic part with at least one a_j≠0. So q=x_1, products such as x_1x_2, cones and hyperboloids are outside the question. Completing squares in the m variables with a_j≠0 leaves an affine function of the other d-m variables:
- nonzero linear part: rotate it onto one axis, reflect to get β>0, absorb the constant by a translation. This is A, and it needs m≤d-1.
- zero linear part: constant negative, zero or positive gives B, C, D, each for 1≤m≤d.

Nothing is omitted. x_1² alone is C with m=1; x_1²-1 is B with m=1; x_1²+x_2 is the parabola. For d=2 the forms are parabola, strip, ellipse, double line, point and the two empty cases, all covered. For p=1 the sphere S^0 has only degrees n=0,1, and every statement stays true or is empty.

**Does it answer the question?** Yes for existence of an entire harmonic solution, and it proves more: f=qg+h with g entire. That is also how the source describes the slab result it cites as the known unrestricted case. **Scope caveat:** Theorem 2 also bounds the order of h by the order of f. PROOF.md proves no order bound and says so. If f has finite order ρ≥1 (or ≥1/2 for paraboloids), whether some h has order ≤ρ remains unanswered.

## 3. Line-by-line check

**§0, from traces to division.** In A the complex zero set is a graph over C^(d-1), and real points determine entire functions there. In B with m≥2 the set {Σω²=1} is connected (also for m=2, where it is C*) and the real sphere is maximally totally real. In B with m=1 there are two hyperplanes. dq≠0 on the complex zero set in A and B (in B, dq=0 forces the quadratic part to vanish, contradicting γ>0), so (f-h)/q is entire. C and D do not use traces: C is a direct Fischer decomposition, D inherits f=qg+h from B. So the small real zero sets cause no problem.

**Lemma 1.** Metric, density, gradient form, equation (1.1), focal set and the fold for m_*=1 all rederived. The Jacobian vanishes only at r=0=y_1, whose image Z has codimension 2.

**Lemma 2.** All components rederived, including (2.3), D_(n+2)Φ=0, Φ(0), D_(n-2)Θ=0, Θ(0)=μ(μ-2), and the matching with (2.2). The cases p=1 (μ=-1 or 1) and p=2, n=0 (μ=0) are consistent because the Y^- terms vanish. (2.5) is correct; the product for c_n gives a binomial-type factor e^(CM)2^n, no factorial.

**Lemma 3, Prop. 4.** (3.2) uses that W is nondecreasing, which holds. (b) and (c) are uniform down to r=0. Coercivity: |E+λ𝒱|≥½(E+|λ|𝒱) for |arg λ|≤2π/3; the ζ-terms are absorbed for large C_0. In the weighted estimate the commutator lives in degrees ≥N-1 with N~C_S M, where 𝒱≤CE/k², so its size is (|λ|/N²+|ζ|/N)E, uniformly small. The right side is a(G,·) in degrees ≤n+2≤N, where the weight is 1. The loss e^(2SN)=e^(CM) is linear in M. This is the key point, and it is right.

**Lemma 5.** The infinite system is continued with a weight exponent decreasing in r. The constant in front of k comes only from diagonal terms and does not depend on the starting exponent σ_0, so σ_0 can be chosen last. The couplings cost CM.

**Prop. 6.** Convergence, the limit equation, the parity argument at r=0 (odd part: u''(0)=0 from the equation, so the extension is C²), W^(1,2) near the focal set, and removal of a closed set inside a codimension-2 submanifold are correct. The bound e^(C_A M) follows since |ζ|≤|λ|^(1/2)≤M.

**Lemmas 7, 8.** Correct. The counting (words 2^j, j=k+2e; k+e lowering steps, each ≤4K²; κ!≤K^κ) gives the stated bound.

**Prop. 9, where a factorial could hide.**
- |c_n|≥1 on the contour: |ζ|(2j+p)≤2K²≤|λ|/2 and (2j+p)(2j+p+2)≤4K²≤|λ|/2 for C_1≥8. So dividing by c_n costs nothing.
- T_j(λ)λ^(-j-1) ≤ Λ^(-j-1)e^(Λ/K), with Λ/K=C_1K linear in the degree.
- Arc: length O(Λ), factor e^(C_1K+C_A√C_1 K). Rays: e^(-s/2K+C_A√s) integrates to O(K)e^(C_A²K).
- ζ-circle: K^(-(κ-2e)). Powers of K: (2k+2e+κ)-(κ-2e)-2(k+2e)=0. At most K terms.
- Singularities: the solution exists for every admissible (λ,ζ), including all of the contour for every K, by coercivity. No distance to a pole enters, so there is no small denominator. The admissibility constant C_0 depends only on the quadric.

Total: C_A^(n+2k+κ+1) with C_A depending on the ball and the quadric only.

**§6, §7, §8.** The Cauchy estimate is used with ϱ=2eC_A after the ball is fixed, which is legitimate because G does not depend on the ball. Polarisation costs κ^κ/κ!≤e^κ. In B the factor κ! is cancelled by Λ^(-j)=K^(-2j) up to one power of K. In C the loss is polynomial.

## 4. Remarks (none is a gap)

1. **C depends on Theorem 3 of the source.** The source proves it through a zero estimate stated for n≥3 but applied for n≥1. The inequality itself holds in my numerical check (m<40, d=2,3,4,5,8; true value at least 1.15 times the claimed one). Any polynomial lower bound suffices, and here is a self-contained one. Let g be homogeneous of degree m. For d even write points of the sphere as (sin φ, cos φ·ω'). Then T(φ)=g·cos^((d-2)/2)φ is a trigonometric polynomial of degree ≤D=m+(d-2)/2 and |T|² is |g|² times the surface density. Since sup|T|²≤(2D+1)/(2π)·∫|T|², the set |sin φ|<η, of length 4 arcsin η, carries at most half of ∫|T|² when η=c/(D+1). Hence <x_1²g,g>≥(η²/2)<g,g>. For d odd regard g as a function on R^(d+1): by homogeneity the integrals over the two spheres differ by a factor depending only on the degree, and the factors for degrees 2m and 2m+2 have ratio (2m+d)/(2m+d+1)≥1/2.
2. **Order of h.** See the caveat in section 2. The headline "affirmative" should keep the words "existence" and "no order bound".
3. **Earlier conjecture.** Khavinson-Lundberg-Render (arXiv:1602.02837, concluding remarks) conjecture that for arbitrary entire data on ellipsoidal cylinders *every* solution is entire. PROOF.md gives existence of one entire solution, not that stronger statement. Its "Not claimed" paragraph is accurate; the conjecture deserves a citation.
4. **Continuity in (λ,ζ)** in Prop. 6 is only sketched. The sketch is complete enough: Lax-Milgram continuity, uniform tails, then ODE dependence.
5. The search section of PROOF.md mentions four queries to hexagonmath.org search. The brief now forbids automated use of that page; I made none.

## 5. Independent numerics

Own code, nothing shared with the author's or the first referee's scripts. Floating point at 230-700 bits; illustration, not proof. "Lap" is a central-difference Laplacian, so its size is the truncation error h² (h=10⁻⁸ to 10⁻¹²). Growth is max|G|^(1/N) over sample points of the spheres of radius 1 and 2; it is a sample, not a rigorous supremum.

**R³, round sections, degrees up to 40** (`closed_r3.py`): paraboloid 2z=|x|²-1 with data Y_n|y|^(2k), circular cylinder with data Y_n t^κ.

| quadric, data | N | trace error | Lap | radius 1 | radius 2 |
|---|---|---|---|---|---|
| paraboloid (n,k)=(4,8) | 20 | 5e-59 | 5e-24 | 1.17 | 1.82 |
| (2,15) | 32 | 9e-68 | 2e-21 | 1.17 | 1.98 |
| (0,20) | 40 | 3e-63 | 4e-20 | 1.20 | 1.98 |
| (5,16) | 37 | 1e-67 | 4e-21 | 1.19 | 1.78 |
| cylinder (n,κ)=(4,16) | 20 | 8e-59 | 4e-25 | 0.80 | 1.76 |
| (2,37) | 39 | 2e-74 | 3e-25 | 0.91 | 1.84 |
| (0,40) | 40 | 3e-73 | 2e-24 | 0.92 | 1.89 |
| (20,20) | 40 | 2e-76 | 1e-29 | 0.76 | 1.67 |

The N-th roots stay flat, as Prop. 9 says. With low-degree data the values agree for C_1=0.5, 1 and 8, so the contour may be moved.

**R⁴, paraboloid × line, the full double contour** (`r4_contour.py`, φ_n through 1F1):

| (n,k,κ) | N | trace error | Lap | radius 1 | radius 2 |
|---|---|---|---|---|---|
| (1,1,2) | 5 | 9e-29 | 2e-16 | 0.77 | 1.30 |
| (3,0,5) | 8 | 5e-29 | 5e-18 | 0.78 | 1.41 |
| (2,2,8) | 14 | 8e-30 | 2e-16 | 0.83 | 1.34 |
| (6,3,8) | 20 | 3e-33 | 8e-17 | 0.85 | 1.27 |
| (8,5,10) | 28 | 5e-36 | 6e-17 | 0.88 | 1.35 |

For (1,1,2) the contour exactly as in PROOF.md (|ζ|=K, Λ=8K²) and a smaller one give the same value to all 13 printed digits.

**Elliptic sections** A=(1,1.7), where the modes couple (`elliptic.py`; method: elliptic coordinate, diagonalised angular matrix, Taylor series):
- `elliptic_pde.py`: at λ=9e^(1.9i), ζ=1.1e^(0.7i), for four data, (Δ+ζ²)H is ≤3e-30 at points inside, across the focal set, near Z, outside and far out; wall trace error ≤4e-120. For the cylinder section (ζ=0) the residual is ≤2e-29. This tests Lemma 2 (with ζ≠0), Lemma 5 and Prop. 6.
- `growth_in_M.py`: log|H|/M for |λ| from 25 to 1600, arg λ = 0 and 2π/3, ζ=0 or |ζ|²=|λ|/8, n=0 and 4, stays below 0.35 (points with |P|~0.6) and 1.25 (|P|~2). This is (4.1).
- `ellipse_check.py`: λ=0, data cos 2θ gives the classical polynomial (2(x_1²-x_2²)+δ)/(2+δ) to 1e-120.
- `elliptic_contour.py`, contour solutions in R³:
  | quadric, data | N | trace error | Lap at a point on the focal set | radius 1 | radius 2 |
  |---|---|---|---|---|---|
  | elliptic cylinder, n=0, κ=2 | 2 | 6e-13 | 2e-18 | 0.66 | 1.94 |
  | n=2, κ=10 | 12 | 2e-24 | 1e-18 | 0.74 | 1.54 |
  | n=2, κ=28 | 30 | 1e-24 | 1e-19 | 0.86 | 1.61 |
  | elliptic paraboloid, n=0, k=1 | 2 | 7e-17 | 2e-18 | 0.92 | 2.37 |
  | n=2, k=3 | 8 | 4e-24 | 7e-20 | 1.08 | 1.79 |
  | n=2, k=7 | 16 | 8e-26 | 5e-17 | 1.13 | 1.92 |
  | n=10, k=5 | 20 | 1e-30 | 1e-19 | 1.12 | 1.73 |

  The trace errors come from cutting the rays at a finite length.

**Data of infinite order** (`infinite_order_sum.py`, paraboloid in R³, contour solutions of all monomials summed up to degree 36; the last term is on sample points at distance about 1.4-1.7 from the origin):

| data | last term N=12 | N=36 | trace error N=36 | Lap |
|---|---|---|---|---|
| exp(exp(x_1/2)-1) | 3e-6 | 9e-18 | 2e-21 | 5e-17 |
| Σ (x_1/2)^N/(N!)^(1/10) | 5e-5 | 6e-11 | 2e-21 | 6e-17 |

The sums settle to 12 digits. The second series is entire of order 10, the first of infinite order. A run to degree 42 was stopped by the time limit after degree 36.

## 6. Consistency and priority

- **Obstructions.** None known. The order bounds 1-β/2 come from the method: the polynomial (Fischer) solution loses a power of N per step. Harmonic functions vanishing on a cylinder or paraboloid exist (order 1, respectively 1/2), so the solution is not unique, and the K-dependence of G (through e^(λ/K)T_j) only changes G by such functions. Khavinson-Lundberg-Render (1602.02837), Khavinson-Lundberg-Render on slabs (1602.01823) and Render-Aldaz (2209.03134: "a positive answer is possible") all expect a positive answer.
- **Ellipsoid.** Unique solution, λ=0, bound C_A^(N+1): the Khavinson-Shapiro theorem is recovered.
- **Priority.** No solution without order restriction found. Searched: arXiv API (authors Render, Aldaz, Khavinson; abstracts with "Fischer decomposition", "entire data", "Khavinson-Shapiro", "Dirichlet problem" + ellipsoid), OpenAlex (0 works cite 2404.16735; lists citing 2209.03134, 1602.02837 and 1602.01823 read by title), Crossref, zbMATH Open, Zenodo (0 hits), four web searches, one of them limited to hexagonmath.org, zenodo.org and github.com. The nearest new item, *Proof of the planar Khavinson-Shapiro conjecture* (arXiv:2608.29909, August 2026), is a different question (seen by title). Several arXiv queries first came back empty; those for Lundberg returned nothing on repetition, and the Gardiner query returned only a physicist of that name, so zbMATH was used for Gardiner. Not opened: the Expo. Math. paper of Gardiner and Render (title only), the journal version of the source, the papers in the citing lists. An empty search is weak evidence.

## 7. Not checked

- No formal verification. The constants C_A, C_0 are not explicit and I did not compute them.
- My numerics cover p=2 only (the other scripts cover p≤2); p≥3 rests on the hand derivation and, for Lemma 2, on the author's exact script, which I read but did not rerun.
- The sources quoted by Aldaz-Render for their Theorem 3; the two older repository notes (PROOF.md does not use them).

## 8. Comparison with the first referee (written after sections 1-4)

- **Same verdict** in every case. The recount of Prop. 9 agrees term by term, and so do the points singled out (C_0 independent of S, loss in Lemma 5 independent of σ_0, Lemma 7 used only at the wall).
- **What the first report has and mine lacks:** the direct comparison of G with the polynomial solution and its factorial growth, with the difference matched to residues at the resonances. It explains why the construction is needed. My section 6 is consistent with it.
- **What this report adds:** high-precision tests at degrees 20-40, where theirs stop at 24 with coarse quadrature; elliptic sections with ζ≠0 across the focal set; a test of (4.1) in M; summation for infinite-order data; a replacement for Theorem 3 of the source; the caveat on the order of h; the earlier conjecture of Khavinson-Lundberg-Render.
- **No disagreement** on mathematics. "Remarks added after the review" in PROOF.md is accurate. Its remark 6 (Theorem 3 not rechecked) can now be updated with section 4, remark 1.
- Two AI readers agreeing is still not human peer review.

## 9. Files

Python with gmpy2, mpmath and python-flint. `closed_r3.py 500 0.5` (8 min), `r4_contour.py 0 1 2 3 4 5` (10 min), `elliptic_pde.py` (10 s), `growth_in_M.py` (2 min), `ellipse_check.py`, `elliptic_contour.py EP3,2,3` (5-11 min per case), `infinite_order_sum.py 36` (13 min). `closed.py` and `elliptic.py` are modules.
