> **ID:** `Wave 59.6` · **Category:** Partial Theorem
> **Field:** Analysis, probability and optimization · **Source Year:** 2025
> **Target / Source:** [arXiv:2507.01353](https://arxiv.org/abs/2507.01353)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/gaussian-radon-dimension-three.py`](checks/gaussian-radon-dimension-three.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Chan et al. (2025; DCG 2026, n=d+2) and the unrefereed EvidencePress candidate (Nov 2026, n=d+3 log-concavity); retained scope is strict ordinary concavity in d=2,3 at n >= d+4.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-59-6.md)

---

# Gaussian convex-hull intersection probabilities in dimensions two and three

**Target.** Chan–Kalai–Narayanan–Ter-Saakov–White, [arXiv:2507.01353, Conjecture 7.2(2)](https://arxiv.org/abs/2507.01353), also [OP-00268](https://clopen.solutions/OP-00268/), conjectures log-concavity in the split size of Gaussian convex-hull intersection probabilities in every dimension. This proof closes the entire planar family, and gives the stronger property of ordinary strict concavity there. It is not a solution in arbitrary dimension.

Put q_k = P(the hull of the first k of n independent standard planar Gaussian points meets the hull of the other n-k). Then for every n≥4 and 2≤k≤n-2,
q_{k-1}+q_{k+1}<2q_k.
The assertion remains true for iid Gaussians with a common nonsingular covariance by affine invariance.

## Projection sweep

Write p_k=1−q_k for strict separability and l=n-k. For a finite sample in generic position, sweep a unit projection direction around the circle and record the k smallest projected points. Every strictly separable k-set occurs. The feasible directions for a fixed set form a single open arc: their cone is the intersection of open half-planes through the origin defined by all pairwise inequalities between the set and its complement; it lies in an open semicircle and is convex. Thus the number of such sets is the number of transitions. One transition occurs at each directed normal to a line through two sample points with k−1 other points below their projection. Distinct relevant ties are almost surely separate. For a fixed unordered pair its midpoint is a standard planar Gaussian scaled by 1/√2, independent of the difference, which determines the normal. Its projected threshold T therefore has variance 1/2, and the other projections are independent standard normals. Taking the expected transition count and dividing by binom(n,k) gives
p_k = k l ∫_0^1 u^{k−1}(1−u)^{l−1} w(u) du,
where w(u)=√2 exp(−(Φ⁻¹(u))²/2) is the density of Φ(T). Here Φ is the standard normal cdf. The density is symmetric, vanishes at the endpoints and is strictly concave: with φ the standard normal density, w(u)=2√π φ(Φ⁻¹(u)); its derivative is −2√π Φ⁻¹(u), strictly decreasing.

## A convexity lemma for the integral

For any symmetric nonnegative concave w on (0,1), vanishing at both endpoints, the sequence p_k just defined is convex over 1≤k≤n−1. For the proof set l=n−k, m=l−k≥0 by symmetry and k≥2. Write
A₀=(k−1)(l+1), B₀=(k+1)(l−1), C₀=kl.
The integrand of p_{k−1}+p_{k+1}−2p_k, paired at u and 1−u for 0<u<1/2, is w(u) times a positive factor times
P(x)+x^m x² P(1/x),
where x=u/(1−u) and P(x)=A₀−2C₀x+B₀x². The polynomial is reciprocal of degree m+2; its coefficients, in increasing order before combining coincident powers, have at most four sign changes (two from each quadratic, both of which begin and end positive). For m=0,1 the merged polynomials give at most two changes directly, and for m=2 the overlap is between two positive terms. Descartes' rule thus gives at most four positive roots with multiplicity; reciprocal pairing and the negative value at x=1 imply at most two in (0,1), while the value at zero is positive. Consequently it changes sign exactly once on (0,1), from positive to negative.

Compare with w_△(u)=min(u,1−u). On (0,1/2], w(u)/u is nonincreasing by concavity. Let c be the unique sign-change point in the u coordinate. Multiplying the paired integrand for w_△ by w(u)/u therefore gives an integral at least w(c)/c times the triangular-weight integral. It suffices to prove convexity for w_△. In the Gaussian case the ratio is positive and the inequalities are strict away from c.

## The triangular benchmark

Let Z=2^n, b=binom(n,k) and S=sum_{j<k} binom(n,j). Integration of the two incomplete beta integrals at 1/2 (equivalently, the usual binomial tail identity, obtained by differentiating the finite binomial sum) gives
Z b p_k^△ = k Z + (l−k) S − k b.
At k−1 replace b by bk/(l+1) and S by S−bk/(l+1); at k+1 replace b by bl/(k+1) and S by S+b. Substitution yields
Z b (p_{k−1}^△+p_{k+1}^△−2p_k^△) = A Z + C S − D b,
where
A=[2k²+(k−1)m²−(k+1)m]/[k(k+m)],
C=m(6k+m²+3m+2)/[k(k+m)],
D=(4k+m²+m+2)/(k+m).
Here A>0 because its numerator is at least 8+m²−3m>0 for integer k≥2 and m≥0; C≥0. Use Z/b≥1+l/(k+1)+k/(l+1) and S/b≥k/(l+1), obtained by retaining just the neighboring binomial terms. The resulting lower bound for (AZ+CS−Db)/b factors as
[(k²+km−2k−m−1)(2k²+2km²+2km+2k+m³+2m²+m)]/[k(k+1)(k+m)(k+m+1)].
The first factor is k(k−2)+(k−1)m−1, nonnegative except k=2,m=0; in that case direct substitution gives AZ+CS−Db=8. This proves convexity. Taking q=1−p gives concavity and, since q is nonnegative, log-concavity. The Gaussian comparison is strict and thus gives strict concavity at every interior index.

## Prior work and what is new

The conjecture is Conjecture 7.2(2) of Chan–Kalai–Narayanan–Ter-Saakov–White, *Unimodality for Radon partitions of random vectors*, arXiv:2507.01353, published in Discrete Comput. Geom. (2026), [doi:10.1007/s00454-026-00870-6](https://doi.org/10.1007/s00454-026-00870-6) (same numbering); their Theorem 1.1 (ultra log-concavity of the Radon-partition distribution) gives the case n=d+2. The case n=d+3 is claimed in [*A one-point extension of Gaussian Radon log-concavity*](https://evidencepress.org/releases/gaussian-radon-one-point-extension/) (Evidence Press, 6 Nov 2026, anonymous, AI-assisted, self-described as an unrefereed candidate awaiting verification; Zenodo 10.5281/zenodo.23997793); this entry does not depend on it, but the spatial case n=6 rests on it alone. The problem is restated for n≥d+3 as clopen OP-00268 (from AIM Open Applied Problems, entry 598). White, arXiv:2507.05449, expresses such Radon-partition probabilities through conic intrinsic volumes but does not address log-concavity in k.

The source proves the unique-Radon case n=d+2, and the already public EvidencePress result covers n=d+3. Neither is claimed here; for d=2 our new regime is n≥6. The projection-sweep equivalence between planar k-sets and k-edges is classical. The novelty candidate is the convexity lemma and its all-order planar application. The original paper, EvidencePress result, exact-target/registry, indexed public GitHub/Lean and nearby Gaussian k-set literature were checked; no matching general planar concavity proof surfaced. The conjecture for still-uncovered higher-dimensional families is not claimed.

## Extension: dimension three, also all orders

Now take iid Gaussian points in three dimensions. Write p_k(n,3)=1−q_k(n,3), and define an auxiliary sequence on M points for a symmetric weight w by
T_k(M;w)=k(M−k)∫_0^1 u^{k−1}(1−u)^{M−k−1}w(u)du
for 1≤k≤M−1, putting T_0=T_M=0.

For a fixed spatial point configuration in generic position, sweep the directions over the unit sphere. The k-sets are the faces of the embedded diagram of bottom-k projections. Each feasible cell is the spherical section of a convex cone of strict inequalities, hence a topological disk. On the boundary diagram, any tie between two points at ranks k,k+1 gives an arc. A relevant triple tie contributes a trivalent vertex exactly when k−1 or k−2 points project strictly below its value, corresponding to selecting one or two of the three tied points. Two independent simultaneous pair ties at different ranks can have at most one relevant tie, hence create no branching. Other degeneracies have probability zero. Degree-two vertices can be inserted along closed curves if needed. Euler's formula together with the degree sum gives #cells = 2 + (#trivalent vertices)/2.

Each unordered triple has two unit normals to its affine plane. Its centroid, which determines the tied projected value, is independent of the two differences and has variance 1/3 in any unit direction. Thus the relevant probability conditional on the normal is obtained from a binomial count of n−3 independent projections below threshold Φ(T), T with variance 1/3. Taking expectations gives
p_k(n,3) = 2/binom(n,k) + [(n−k)T_k(n−1;w₃)+k T_{k−1}(n−1;w₃)]/6,
where w₃(u)=√3 exp(−(Φ⁻¹(u))²).
This counts every strict separation and does not assume disjoint hulls can be separated by a line parallel to a coordinate plane.

### A second triangular comparison

The planar one-sign-change argument applies to T's second differences even for some weights that are not concave. It needs only that the ratio to a symmetric reference weight be nonincreasing on (0,1/2]. Use w₂(u)=12 min(u,1−u)². For z=Φ⁻¹(u)<0, the logarithmic derivative of w₃ equals −2z/φ(z). The strict elementary Mills inequality −z Φ(z)<φ(z) follows by bounding −z by −t as t runs from −∞ to z, and integrating −tφ(t). Hence w₃(u)/u² is decreasing. It is enough to show T_k(M;w₂) convex for M≥6, 2≤k≤M−2.

For this check set l=M−k, m=l−k≥0, N=M+1, B=2^N, b=binom(M,k) and S=sum_{j<k} binom(N,j). Two incomplete beta integrals now give
N B b T_k(M;w₂)/12 = k(k+1) B + m N S − [k N(M+2)/(l+1)] b.
As before, shifting k by one gives (after multiplying the second difference by N B b/12) the expression A B + C S − D b, where
A=(l+1)(k−1)+(k+1)²(k+2)/l−2k(k+1),
C=N[(l+1)(m+2)/k+(k+1)(m−2)/l−2m],
D=N²(4k+m²+4)/[l(l+1)].
A and C are nonnegative: C/N is the earlier C for the first triangular benchmark. The numerator of A over l is 2k²+4k+2+(k−1)m²−(3k+1)m. At k=2 it is m²−7m+18>0; the difference for k≥2 is (k−2)[2(k+2)+4+m²−3m], also nonnegative.
Keeping the six neighboring terms gives B/b≥2 sum_{i=-3}^3 binom(M,k+i)/b. Also S/b≥sum_{i=-3}^{-1} binom(N,k+i)/b. Here binomials with negative index are zero. Substitution yields the rational polynomial inequality certified by `gaussian-radon-dimension-three.py`: after canonical cancellation its denominator is (k+1)(k+2)(k+3) times the product of l,...,l+4. The numerator has only nonnegative coefficients when shifted by k=3+K, and when specialized to k=2, m=2+J, in both cases with nonnegative new variables. This covers all M≥6. The code displays the two coefficient checks and is reproducible with exact symbolic arithmetic.

For 3≤k≤n−3, the second difference of the bracket in the spatial formula is
(n−k−1) Δ² T_k(n−1;w₃)+(k−1) Δ² T_{k−1}(n−1;w₃),
where Δ² denotes the centered second difference. It is nonnegative by the comparison, and the 2/binom(n,k) term is strictly convex, giving strict convexity of p_k(n,3).

### The end inequality

For k=2, by symmetry the only remaining edge, the second difference of the bracket is
(n−5)T₁(n−1;w₃)+(7−2n)T₂(n−1;w₃)+(n−3)T₃(n−1;w₃).
Its paired kernel again has the form P(x)+x^(n−5)x²P(1/x), up to a positive factor. The quadratic's coefficients are (n−5)(n−2), −2(2n−7)(n−3), 3(n−3)(n−4). They have signs +,−,+, and P(1)=−2(n−2). The same root argument gives exactly one sign change. For n≥12 use the triangular-square benchmark: the displayed linear combination for w₂, divided by 6, is
4[2^n(n−11)(n−8)−12n(n+6)]/[2^n n(n−1)(n−2)].
It is positive at n=12 and stays positive, since 2^n/[n(n+6)] is increasing and so is the product (n−11)(n−8). For n=7,...,11 the companion code encloses just the edge second difference in the original spatial formula, including its 2/binom(n,k) part. It uses exact rational upper and lower bounds on Gaussian masses from the alternating Taylor series for the error integral (128 terms), Machin's formula for π, and monotone endpoint envelopes for the moments at mesh 1/128. The finite tail over |x|>6 is included in the upper bound. All five lower bounds are positive. Orders n=5 and n=6 are the previously known unique-Radon and one-extra-point families, and are not necessary for the new scope.

**Combined classification:** proves strict ordinary concavity for the original probabilities in dimensions two and three for all n≥d+4; the all-dimensions conjecture remains open. The stronger ordinary concavity claims above apply only as proved; no novelty credit for the prior n=d+2 or n=d+3 log-concavity.

## Reproducibility

Role: **THEOREM-CRITICAL** for the three-dimensional extension (the planar theorem uses no computation). Command (from this directory): `python3 checks/gaussian-radon-dimension-three.py` (needs `sympy`; exact rational arithmetic; about 30 s, one core). It (i) builds the lower bound $`2Ab+CS-D`$ from the displayed $`A,C,D`$ and the retained neighbouring binomial ratios, checks the denominator, and checks that the numerator has only nonnegative coefficients after $`k\mapsto k+3`$ and after $`k=2,\ m\mapsto m+2`$ (this is the convexity of $`T_k(M;w_2)`$ for $`M\ge6`$); (ii) encloses the full edge second difference $`p_1+p_3-2p_2`$ of the spatial formula for $`n=7,\dots,11`$ with certified rational bounds (Machin enclosure of $`\pi`$, 128-term alternating series for $`\Phi`$, mesh $`1/128`$ on $`[-6,6]`$, tail mass added to the upper bound). Expected output: `Positive benchmark expansions: 63 9 terms.` then five lines `n certified lower bound on edge second difference …` with values about 0.0770, 0.0940, 0.1158, 0.1387, 0.1608 for n = 7,…,11. The code takes the closed forms of $`T_k(M;w_2)`$ and the coefficients $`A,C,D`$ as given; those are derived by hand above.
