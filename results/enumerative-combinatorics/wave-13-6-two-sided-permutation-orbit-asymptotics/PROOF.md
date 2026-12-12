> **ID:** `Wave 13.6` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [Bouthat–Tripathi, Problem 3](https://arxiv.org/html/2508.07463v1#S5)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Supporting Proofs:** [`supporting/FIXED-K-PERMUTATION-ORBIT-ASYMPTOTICS.md`](supporting/FIXED-K-PERMUTATION-ORBIT-ASYMPTOTICS.md)
> **Scope & Prior-Work Credit:** Answers Bouthat–Tripathi Problem 3 (sharp rate 2^(k−2) n^(−2(k−2)) for each fixed k ≥ 3) with an all-orders expansion for fixed k; Bouthat–Tripathi's O(n^−2) bound and the k = 3 sharpness are theirs, and the centralizer-sum expansion framework is Ben Geloun–Ramgoolam's. The same sharp rate for every fixed k ≥ 3 is Theorem 1 of Z. He, Zenodo [10.5281/zenodo.24806653](https://doi.org/10.5281/zenodo.24806653) (v1.0, created 4 Dec 2026, 01:20 UTC); the all-orders expansion appears in its v1.1 ([10.5281/zenodo.25063799](https://doi.org/10.5281/zenodo.25063799), created 10 Dec 2026, 23:14 UTC, after this collection's public release). (Internal duplicate 18.1 merged, not double-counted.)
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.24806653](https://doi.org/10.5281/zenodo.24806653)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED-AFTER-REPAIR (one discarded-profile bound corrected; the sharp rate is also in a December 2026 Zenodo note, see Provenance) — [report](../../../review/reports/wave-13-6.md)

---

# The sharp fixed-size error for two-sided permutation-subset orbits

**Target.** Bouthat and Tripathi, *Number of orbits of k-subsets of permutations*, [arXiv:2508.07463, §5 Problems 3 and 4](https://arxiv.org/html/2508.07463v1#S5); J. Algebraic Combin. 63 (2026), article 42, [doi:10.1007/s10801-026-01541-8](https://doi.org/10.1007/s10801-026-01541-8). This gives a draft full answer to Problem 3 for every fixed k≥3 (the range of the source asymptotic), and the all-orders expansion and coefficient interpretation of Problem 4 in the natural fixed-k reading. “Fixed n” there appears to be a typo: n is the asymptotic variable. Count as one slot. No priority claim before an independent audit.

## Theorem

Let N=n!, T(n,k) be the number of orbits of k-element subsets of S_n under two-sided translation, Lambda(n,k)=binom(N,k)/N², R=T/Lambda−1 and s=k−2. For every fixed k≥3 and integer D≥2, as n→∞,

```math
R(n,k)=\sum_{d=2}^{D}\frac{\sum_{\mu\vdash d,\ m_1(\mu)=0}z_\mu^s}{(n)_d^s}
+ O_{k,D}(n^{-(D+1)s}),\qquad (n)_d=n(n-1)\cdots(n-d+1).
```

In particular R(n,k)~2^{k−2} n^{−2(k−2)}. The next moved-support contribution is 3^s/(n)_3^s. For k=2 the ratio instead grows, since T(n,2)=p(n)−1 and Lambda→1/2.

Here z_mu is the order of the centralizer of any fixed representative of cycle type mu. The coefficient of n^{−j} is the sum, over 2≤d≤floor(j/s) and fixed-point-free cycle types mu on d letters, of z_mu^s times the number of multisets of cardinality j−ds from {0,…,d−1}×[s] with each item (a,c) additionally colored in one of a colors. Equivalently, choose a multiset from a stock of sum_{a<d}as distinct colors, and choose s ordered centralizer elements of that representative. This follows by expanding the factors (1−a/n)^−s. The coefficients are nonnegative integers.

## Proof

Use the source's Burnside formula (Corollary 2.3). A pair of types nu_1,nu_2 has weight 1/(z_1 z_2) where the weights sum to one over all type pairs. If F_j denotes the number of points of S_n lying in action cycles of length exactly j, the partition lambda of k with multiplicities m_j contributes product binom(F_j/j,m_j), subsequently divided by Lambda. The identity pair contributes exactly 1 to T/Lambda. Singletons are possible only for identical types nu and then F_1=z_nu. All F_j are at most N.

**Discard all non-singleton profiles with exponentially small error.** Put ell=sum m_j, h=k−ell. Using binom(F_j/j,m_j)=O_k(N^{m_j}), the total contribution of any one profile is O_k(N^{2−h}); h≥3 is sufficient. If h=2, the non-singletons are either one 3-cycle or two 2-cycles. Keep one factor F_p/N with p=2 or 3 instead of bounding all factors by constants. Source Lemma 3.2 bounds this factor by p^{(1−n)/p} sqrt(z_1 z_2). Its weighted sum is at most p^{(1−n)/p} p(n), since sum z_nu^{−1/2}≤sqrt(p(n)) by Cauchy–Schwarz and sum z_nu^{−1}=1. This is exponentially small. If h=1, there is one 2-cycle and a=k−2≥1 singletons. Sum only over identical types. Using F_2≤N gives the total bound O_k(N^{−a−1} sum_{nu≠id} z_nu^{a−2}). For a=1 the sum is ≤1; for a≥2 it is ≤p(n)N^{a−2}. Both bounds are smaller than any power of 1/n.

> **Repair (verification campaign).** The exponent above is off by $`N^2`$: the relative contribution of this profile is $`(k!+o(1))N^{2-k}\sum_{\nu\ne1^n}z_\nu^{-2}\binom{z_\nu}{a}\frac{F_2}{2}\le C_kN^{-a}\sum_{\nu\ne1^n}z_\nu^{a-2}F_2`$, so $`F_2\le N`$ gives $`O_k(N^{1-a}\sum_{\nu\ne1^n}z_\nu^{a-2})`$. For $`a\ge2`$ this is $`O_k(p(n)/N)`$, as needed. For $`a=1`$ ($`k=3`$, profile $`(2,1)`$) it is only $`O(1)`$; there use source Lemma 3.2 at the prime 2 with $`\nu_1=\nu_2=\nu`$, $`F_2/N\le2^{(1-n)/2}z_\nu`$, which bounds the contribution by $`C\sum_\nu z_\nu^{-1}\,2^{(1-n)/2}z_\nu=C\,p(n)2^{(1-n)/2}`$ (this is Bouthat–Tripathi, Proposition 4.2, case $`k=3`$, $`\lambda=(2,1)`$). Both bounds are smaller than any power of $`1/n`$, so the conclusion stands.

**All singleton profiles.** Their nonidentity contribution is

```math
\frac{N^2}{(N)_k}\sum_{\nu\ne1^n}\frac{(z_\nu)_k}{z_\nu^2}
=\sum_{\nu\ne1^n}(z_\nu/N)^s+O_k(p(n)/N).
```

Indeed (z)_k=z^k+O_k(z^{k−1}) uniformly on integer z≥1 and the denominator relative correction is O_k(1/N). Thus the ratio equals the all-singleton centralizer-power series up to exponential error.

**Small supports give every inverse-power term.** Delete the fixed points of a type nu to obtain a type mu with d moved letters. Then z_nu/N=z_mu/(n)_d. If m_j are the multiplicities of mu,

```math
z_\mu=\prod_{j\ge2}j^{m_j}m_j!
\le \prod_{j\ge2}(j m_j)^{m_j}\le d^{d/2}.
```

The product of the largest d factors of n! is at least (N^{1/n})^d≥(n/e)^d. Also p(d)≤2^d (use compositions for this coarse bound). For d≥L=2(D+1), the sum of omitted terms is bounded by the geometric series sum_{d≥L} (2e^s n^{−s/2})^d=O_{k,D}(n^{−(D+1)s}). The finitely many intermediate supports D+1≤d<L have size O_{k,D}(n^{-ds}). The support-2 term is from a transposition, with z_(2)=2, proving sharpness.

## Provenance and novelty boundaries

- **Same theorem elsewhere.** The sharp fixed-$`k`$ rate, in the form $`R(n,k)=(N/z_*)^2\binom{z_*}{k}/\binom Nk+O_k(n^{-3(k-2)})+O_k(e^{-cn})\sim2^{k-2}n^{-2(k-2)}`$ with $`z_*=2(n-2)!`$ (the $`D=2`$ case of the theorem above), is Theorem 1 of Z. He, *Sharp asymptotics and shape obstructions for permutation subset orbits*, Zenodo [10.5281/zenodo.24806653](https://doi.org/10.5281/zenodo.24806653), version 1.0, created 2026-12-04 01:20 UTC, proved by the same Burnside deficit/support decomposition. Version 1.1 of that record (*Uniform expansions, shape obstructions and centralizer powers for permutation subset orbits*, [10.5281/zenodo.25063799](https://doi.org/10.5281/zenodo.25063799), a later record created 2026-12-10 23:14 UTC, after this collection's public release) adds the all-orders expansion with the same centralizer-power coefficients, uniformly in $`3\le k\le N-3`$. Relative to version 1.0, only this writeup has the expansion for $`D\ge3`$, its coefficient interpretation, and the companion strict log-concavity for $`4\le k\le N-4`$; only He's note has the centralizer-power theorem (Problem 5) and explicit small-$`n`$ log-concavity failures.
- Bouthat–Tripathi prove O(n^−2) uniformly and exhibit the sharp uniform obstruction at k=3; the novelty claim excludes the k=3 leading term. Their general fixed-k bound in §5 is O_k(n^{−max(2,k−4)}), not the sharp rate above.
- Ben Geloun and Ramgoolam, [All-orders asymptotics of tensor model observables from symmetries of restricted partitions](https://arxiv.org/abs/2106.01470), J. Phys. A 55 (2022) 435203, derive the corresponding centralizer sum's support expansion in rank three; §4 gives the higher-rank framework. The contribution asserted here is the uniform-in-fixed-k justification for dropping every nontrivial subset-cycle type in the *unordered distinct-subset* problem, and transferring the known centralizer framework (with an elementary tail bound) to that problem. No claim to originate the tensor expansion method.
- Separate Problem 2 (global log-concavity) was already refuted publicly in [trureturing's checked result](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/GroupActions/BouthatTripathiOrbitLogConcavity.html); no solve credit. The left tail indeed has (p(n)−1)² < T(n,3) eventually since T(n,3)≥binom(n!,3)/(n!)². The perturbation audit for the interior, if retained, is a different claim.
- Exact-title, problem-number and rate searches turned up the original source, the tensor results, and the separately resolved Problem 2, not a matching exact sharp-rate theorem for fixed k≥4. This is provisional, not a claim of exhaustive literature coverage.

## Companion: the exact eventual failure sites of discrete log-concavity

For all sufficiently large n, the orbit row fails the strict log-concavity
inequality at k=1,2,3 and their reflections, and is strictly log-concave
at every 4≤k≤N−4. This strengthens the negative threshold answer only
for the *discrete orbit row*, not the piecewise-constant real function.
The prior trureturing disproof uses endpoint failure and is not credited here.
No effective least threshold is claimed.

For k=1 use T(n,1)=T(n,0)=1 and p(n)−1>1. At k=2 the ratio of
T(n,2)^2 to T(n,1)T(n,3) tends to zero, since p(n)=exp(O(sqrt n))
and T(n,3)~N/6. At k=3 the same ratio is asymptotic to
2/(3(p(n)−1)), using T(n,4)~N²/24. It thus suffices to prove

```math
\sup_{3\le k\le N/2} k R(n,k)\to0.
```

At fixed k=3,…,7 this is already proved above. For k≥8, write
B=binom(N,k) and let c_j=F_j/j be the number of cycles of length j.
For a nonidentity pair with no singleton in the chosen profile,
the square of the profile count is at most
$`\prod_{j\ge2}\binom{j c_j}{j m_j}`$: partition the jc_j tokens in
j groups of size c_j and choose m_j in each group. Summing this product
over profiles is at most B by Vandermonde (also include the j=1 group
with zero selected). Cauchy–Schwarz bounds the sum of profile counts
by sqrt(p(k) B). The type weights sum to at most one.

A profile using a singleton requires equal nonidentity types, with
z=c_1. Factor the profile count into sqrt(binom(z,m_1)) and the
remaining product. The latter squared again sums to at most B over
profiles, by the same grouped choice. Hence its total count after
Cauchy–Schwarz is at most sqrt(B p(k) sum_{m=1}^k binom(z,m)).
For z≤k use sum≤2^k, and sum over these types with weights z^−2≤z^−1
totalling at most one. For z>k use sum≤e^k(z/k)^k, by comparing each
term with k^m/m! times (z/k)^k. Since k/2−2≥2 and
A=sum_{nu≠id} z_nu=O(N/n²) (the s=1 support bound above),
sum z^{k/2−2}≤A^{k/2−2}. Altogether

```math
R(n,k)\le \sqrt{p(k)}N^2B^{-1/2}
\left[1+2^{k/2}+(e/k)^{k/2} A^{k/2-2}\right].
```

The rightmost contribution, after multiplying by k and using B≥(N/k)^k,
is at most $`k\sqrt{p(k)}e^{k/2}(C/n^2)^{k/2-2}`$, uniformly vanishing
for k≥8 (for instance p(k)≤2^k and k≤2^k).
For the other terms, $`k\sqrt{p(k)}\le C_\delta e^{\delta k}`$ for
any fixed delta>0. Choose $`0<\delta<\log(2)/2`$. The bound is then
$`C_\delta N^2 e^{(\log(2)/2+\delta)k} B^{-1/2}`$.
It is log-convex in k since binomial coefficients are log-concave, so
its maximum on k=8,…,N/2 is at an endpoint. At k=8 it is O(N^−2);
at k=N/2 it is exponentially small, by
binom(N,N/2)≥2^N/(N+1). This proves the claimed uniform estimate.

For 4≤k≤N/2, by reflection an upper bound on the two neighboring
relative errors is $`\epsilon_n/(k-1)`$ each, with epsilon_n→0.
The binomial log-concavity ratio at k is
$`(1+1/k)(1+1/(N-k))\ge 1+1/k`$.
For large n this exceeds $`(1+\epsilon_n/(k-1))^2`$; the denominator
correction from the two neighbors cannot defeat binomial curvature,
and the numerator correction is ≥1. Reflect for the other half.

## Reproducibility

The proof uses no computation and none is bundled. As a consistency check (not needed by the
proof), expanding the displayed formula at $`k=3`$ gives the coefficients $`2,5,23,106,537`$ of
$`n^{-2},\dots,n^{-6}`$, the rank-three centralizer-sum coefficients of Ben Geloun–Ramgoolam,
and at $`k=4`$ the leading term $`4n^{-4}`$.
