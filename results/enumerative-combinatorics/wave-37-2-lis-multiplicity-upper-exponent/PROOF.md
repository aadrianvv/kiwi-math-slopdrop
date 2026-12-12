> **ID:** `Wave 37.2` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [MathOverflow 510595](https://mathoverflow.net/q/510595)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Answers the upper-bound clause of MO 510595 with the explicit bound limsup log E M_n/√n ≤ 4 − 4 log 2 − 0.16. A strict improvement of 4 − 4 log 2 already follows from the fixed-parameter estimate in Section 2 of B. Pittel, [arXiv:2505.05365v2](https://arxiv.org/abs/2505.05365) (2025; stated for dimension t > 2, the computation works for t = 2), with the Deuschel–Zeitouni lower tail; the explicit constant 0.16 is not in Pittel. The same insertion-rectangle method with a sharper constant, limsup ≤ 4 − 4 log 2 + 2 log L(1/4) ≈ 0.8436, is in Z. He, Zenodo [10.5281/zenodo.25026330](https://doi.org/10.5281/zenodo.25026330) (created 10 Dec 2026, 00:47 UTC), which implies the bound here. The lower bound E M_n ≥ exp(c√n) was proved in Lean in the open-math-agents problem mo-510595 (PR #210437, 6 Dec 2026) and is not treated here.
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.25026330](https://doi.org/10.5281/zenodo.25026330)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED (a stronger bound by the same method is in a December 2026 Zenodo note, and a weaker strict improvement follows from Pittel 2025; see Prior work) — [report](../../../review/reports/wave-37-2.md)

---

# A strict improvement to the first-moment upper exponent for LIS multiplicity

Let M_n count all longest increasing subsequences of a uniform permutation.
[MO510595](https://mathoverflow.net/questions/510595/asymptotics-for-the-number-of-longest-increasing-subsequences-in-a-random-permut)
explicitly asks for an upper bound sharper than
exp((4−4 log 2+o(1))√n), alongside separate lower-bound and limit-law
questions. The upper-bound request is answered by

```math
\limsup_{n \to \infty} (\log E M_n)/\sqrt{n} \le 4-4 \log 2-0.16.
```

The lower-bound and law questions remain open here.

**Statement.** Let $`\pi`$ be a uniform permutation of $`[n]`$, $`L_n`$ the length of its longest increasing subsequence and $`M_n`$ the number of index sets of increasing subsequences of length $`L_n`$. Then
$`\limsup_{n\to\infty}n^{-1/2}\log\mathbb E M_n\le 4-4\log 2-0.16\approx1.0674`$.
The source (MO 510595, 23 April 2026) proves $`\mathbb E M_n\le\exp((4-4\log2+o(1))\sqrt n)`$ and asks for "rigorous asymptotic lower bounds, upper bounds sharper than $`\exp((4-4\log 2+o(1))\sqrt n)`$, or limiting results"; this file answers only the upper-bound alternative.

Use n iid uniform points of the unit square and order them by x to
obtain the uniform permutation of their y ranks. A prescribed k-label
subset is increasing with probability 1/k!. Conditional on increasing,
its ordered x and ordered y coordinates are two independent vectors
of uniform order statistics: coordinate orders are independent of
the sorted vectors and of each other. Put the corners (0,0),(1,1)
at the ends. For i=0,…,k let (X_i,Y_i) be the two lengths of the
insertion rectangle between consecutive points. Its area is X_iY_i.
The rectangles are disjoint up to boundaries, and a longest chain
cannot have any remaining point in any of them, since that point
could be inserted. Conditional on the k chosen points, the
probability of this necessary event is exactly
(1−Σ_i X_iY_i)^(n−k).

Write q=k+1. The two gap vectors separately have the uniform
Dirichlet law on the simplex, i.e. (E_i/Σ E_i) and (F_i/Σ F_i)
for independent iid unit exponential families. Put b=2.12 and a=1.999.
Uniformly for a√n≤k≤b√n, the probability that either total exceeds
1.48q is at most 2 exp(−(0.48−log 1.48)q) by gamma Chernoff.
On the complementary event, using (1−u)^(n−k)≤exp(−(n−k)u),
the conditional chance of empty rectangles is bounded by
exp(−s Σ_i E_i F_i) with s=(n−k)/(1.48² q²). For large n, s≥1/10,
since 1.48² b²<10. To bound the expectation on that event, discard
the event and use independent exponential pairs. Then

```math
E \exp(-(1/10) E_i F_i) = E [1/(1+E_i/10)] \\
\le 1-1/10+2/100 = 0.92,
```

by 1/(1+x)≤1−x+x² for x≥0 and the first two exponential moments.
The unconditional probability of those rectangles being simultaneously
empty is therefore at most 2 exp(−(0.48−log 1.48)q)+0.92^q
≤3 exp(−0.165√n). Both 0.48−log 1.48 and −log 0.92 exceed 0.083,
and 0.083a>0.165. This bound holds uniformly for the entire range.

Thus in this range the expected number of k-chains that could
be longest is at most 3 exp(−0.165√n) binom(n,k)/k!. The elementary
first-moment bound without the filter remains valid for all other k.

Put g(u)=2u(1−log u). By the fixed proportional
[Deuschel–Zeitouni lower-tail large-deviation theorem](
https://arxiv.org/abs/math/9803035), P(L_n<a√n)≤exp(−c_a n) for
some c_a>0 and large n. On that event M_n≤n^(a√n), so its contribution
is negligible on the √n logarithmic scale. For k>b√n, the tail sum
of binom(n,k)/k! is at most exp((g(b)+o(1))√n), applying Stirling
at its first term and the exact successive ratio (n−k)/(k+1)^2≤1/b².
The central-range first-moment terms decrease for k≥a√n, and the log
of the first is at most (g(a)+o(1))√n. Summing O(√n) terms does not
change the leading exponent. Since g(a)−g(2)≤2 log 2·10^(−3)<0.0014
and g(2)−g(b)≥0.24 log 2>0.16, both the central bound and the
unfiltered upper tail save 0.16 in the exponent, as stated.

## Prior work and what is new

*Verification campaign.* (1) B. Pittel, "On increasing sequences formed by points from a random finite subset of a hypercube", [arXiv:2505.05365v2](https://arxiv.org/abs/2505.05365) (14 Jul 2025), Section 2: bounds the expected number $`E[C_\ell]`$ of *maximal* chains (all $`\ell`$ gaps $`[X(i-1),X(i)]`$ empty, a class containing the longest chains) by the first moment times $`O(\ell^t q(x)^\ell)`$ with $`q(x)<1`$ for $`x=\ell/n^{1/t}\ge e^{-\gamma}`$. The theorem is stated for $`t>2`$ but the computation is written for $`t\ge2`$; at $`t=2`$, combined with the Deuschel–Zeitouni lower tail as below, it already gives a strict improvement of $`4-4\log2`$, with a saving of about $`0.06`$ (the campaign's numerical evaluation of $`-2\log q(2)`$ at $`t=2`$). Pittel uses the AM–GM inequality on the gap areas; the explicit saving $`0.16`$ here, from keeping the sum of areas, is not in Pittel. (2) Z. He, "A spacing-Laplace bound for the expected multiplicity of longest increasing subsequences", Zenodo [10.5281/zenodo.25026330](https://doi.org/10.5281/zenodo.25026330), created 10 Dec 2026, 00:47 UTC: the same insertion-rectangle representation and exponential realization of the spacings, with the exceptional event on the totals factored out multiplicatively, giving $`\limsup\le4-4\log2+2\log L(1/4)\approx0.8436`$, $`L(t)=\int_0^\infty e^{-x}(1+tx)^{-1}dx`$. That bound implies the one here; it also credits Pittel for the qualitative improvement. (3) The lower bound $`\mathbb E M_n\ge e^{c\sqrt n}`$ is the formal target of the open-math-agents / Left to Solve problem `mo-510595`, proved in Lean (PR #210437, 6 Dec 2026); it is not used here. *What this file adds:* an elementary self-contained proof of the explicit bound $`4-4\log2-0.16`$; nothing in it goes beyond He's note.

*Original section (scope and prior checks).*

The numerical paper by [Krabbe–Schawe–Hartmann](https://arxiv.org/abs/2003.12847)
studies the entropy of LIS multiplicity. The source question itself
gives the unfiltered first-moment/DZ bound (4−4 log 2). The extra
exponential factor here comes from including the simultaneous
insertion-rectangle vacancies, not from a stronger result on LIS
length. Searches by source ID and exact statistic across preprints,
MO and public agent proofs yielded no matching improved rigorous
bound in the inspected sources. The related Wave 36 result was on
the first value of LIS, not the number of LIS. This is one expressly
asked upper-bound clause, not a resolution of the main distribution
or asymptotic lower-bound problem.
