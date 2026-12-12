> **ID:** `Wave 12.8` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2016
> **Target / Source:** [OEIS A269021, Kotesovec](https://oeis.org/A269021)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** [Hold resolved: Cleared] Credits Kauers–Wang (recurrence), OEIS A269021 (conjectured leading term), and Clifford–Clifford §6.3 (hook factor). Retained scope: uniform two-term far-right linear LIS tail (2m/L^2 - m^2/L^3 + O_eps(N^-2), and +3/(4n) in A269021).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-12-8.md)

---

# A uniform asymptotic for the linear longest-increasing-subsequence tail

> **Editorial precision note (2026-12-09 review):** When applying the exact-length estimate at $`L+1`$ (final step below), use parameter $`\epsilon/2`$ so that $`\epsilon N \le L, N-L \le (1-\epsilon)N`$ implies $`(\epsilon/2)N \le L+1, N-(L+1) \le (1-\epsilon/2)N`$ for $`N \ge 2/\epsilon`$. Credits Kauers–Wang (recurrence), OEIS A269021 (conjectured leading term), and Clifford–Clifford §6.3 (hook factor).

[OEIS A269021](https://oeis.org/A269021) records Kotesovec's 2016
leading conjecture for the number of permutations of length $`2n`$
with LIS at least $`n`$. We prove a uniform two-term version for the
whole linear range. Write $`T(N,L)=\#\{\pi\in S_N:\mathrm{LIS}(\pi)\ge L\}`$
and $`m=N-L`$. For any fixed $`\epsilon>0`$, uniformly for
$`\epsilon N\le L,m\le(1-\epsilon)N`$,

```math
T(N,L)=\binom NL^2 m!\,e^{-2m/L}
\left[1+\frac{2m}{L^2}-\frac{m^2}{L^3}
+O_\epsilon(N^{-2})\right].
```

In particular

```math
T(2n,n)=e^{-2}\frac{(2n)!^2}{(n!)^3}
\left[1+\frac1n+O(n^{-2})\right]
=\frac{16^n(n-1)!}{\pi e^2}
\left[1+\frac{3}{4n}+O(n^{-2})\right].
```

The distinct exact recurrence was already proved by
[Kauers–Wang, 2026](https://arxiv.org/abs/2609.02220).
A recent [sampling paper](https://arxiv.org/abs/2606.02263) treats
the same regime, with a constant-order acceptance lower bound.
No matching uniform correction was found in the prior work checked;
the correction is the key claim independent of the status of the
older leading estimate. This is a draft and has no priority certificate.

## Prior work and what is new

- **Source.** OEIS [A269021](https://oeis.org/A269021) (A. P. Heinz, 2016): a(n) = T(2n, n); the formula line "a(n) ~ 16^n * (n-1)! / (Pi * exp(2))" is V. Kotesovec's (Mar 27 2016), stated without proof. The entry proves it, with the correction factor 1 + 3/(4n), and the uniform linear-range version above.
- **Recurrences.** M. Kauers and C. Wang, *Recurrences for permutations with long increasing subsequences*, arXiv:2609.02220 (Sep 2026), prove two bivariate recurrences valid for n/2 ≤ k (their Theorem 1) and hence the order-4 recurrence for A269021 conjectured by Kauers–Koutschan (arXiv:2303.02793, Conjecture 17). They give no asymptotics; the argument here does not use their recurrences.
- **Hook factor.** The factorization f^{(L,μ)} = binom(N,L) f^μ a_L(μ), with a_L(μ) = Π_j (L−j+1)/(L−j+1+μ'_j) (equal to the content product R_L(μ) above), and the identity #{LIS = L} = binom(N,L)² m! E_Plancherel[a_L(μ)²] are Lemma 6.5 of P. Clifford and R. Clifford, *Exact sampling of permutations with a fixed longest increasing subsequence*, arXiv:2606.02263 (§6.3); their Lemma 6.8 gives only a constant lower bound for this expectation when L ≥ ηN. The union bound on the first row of a Plancherel diagram is also their Lemma 6.7 (with constant 4 in place of K).
- **Standard ingredients.** Robinson–Schensted; the hook-length formula; the Jucys–Murphy content eigenvalues and Plancherel averages as normalized regular traces (see B. Collins, S. Matsumoto, J. Novak, *The Weingarten calculus*, Notices AMS 69(5), 2022).
- **What is new here.** The second-order expansion of E[R_L²] by content moments (E C_1 = E C_3 = 0, E C_1² = E C_2 = binom(m,2)), uniform for εN ≤ L ≤ (1−ε)N, the passage from exact length to the tail, and hence a proof of Kotesovec's asymptotic with its 1 + 3/(4n) correction. Searches (see the review report) found no earlier proof of the leading asymptotic or of the correction; this is a negative search result.

## Reproducibility

No computation is used or bundled (computation role: NONE). In the verification campaign the half-length case was compared, outside the repository, with the 42 terms of the A269021 b-file: n·(a(n)πe²/(16^n (n−1)!) − 1) equals 0.858 at n = 41 and approaches 3/4 at rate about 4.4/n; and the uniform formula was compared with exact hook-length sums for (N, L) = (30,10), (36,12), (48,16), (60,20), (40,20), (60,30), (48,32), where N² times the error of the relative correction stays bounded (between 3 and 150).

## Hook cancellation

Write $`f^\mu`$ for the number of standard tableaux of shape $`\mu`$.
By Robinson–Schensted, exactly-L permutations are counted by the
sum of $`(f^{(L,\mu)})^2`$ over partitions $`\mu`$ of $`m`$
with $`\mu_1\le L`$. All hooks below the first row are unchanged.
If $`c=j-i`$ is the content of a cell $`(i,j)`$ of $`\mu`$, the
first-row hook ratio telescopes column by column:

```math
f^{(L,\mu)}=\binom NL f^\mu R_L(\mu),\qquad
R_L(\mu)=\prod_{(i,j)\in\mu}\frac{L-c}{L-c+1}.
```

Define $`R_L=0`$ when $`\mu_1>L`$. The exact count is thus
$`\binom NL^2m!\,\mathbb E R_L^2`$ under Plancherel measure of size m.

For a fixed $`K>e`$, outside the event that both width and height
of $`\mu`$ are at most $`K\sqrt m+1`$, the probability is
$`\exp(-\Omega(\sqrt m))`$. In fact under Plancherel the width has the
LIS law by Robinson–Schensted; the union bound at length $`k`$
is $`\binom mk/k!\le(e^2m/k^2)^k`$. The height follows by
conjugation symmetry. Thus all polynomially bounded moments
may be restricted to the event with an exponentially small error;
the contribution of $`R_L^2\le1`$ on its complement is negligible.

Let $`C_j=\sum c^j`$ over the boxes of $`\mu`$.
Conjugation gives $`\mathbb EC_1=\mathbb EC_3=0`$.
The Jucys–Murphy content eigenvalues give
$`\mathbb EC_2=\mathbb EC_1^2=\binom m2`$:
use regular-representation normalized trace, equivalently the
coefficient of the identity in the group algebra.
For $`C_2`$, the corresponding operator is
$`\sum_b(\sum_{a<b}(ab))^2`$; for $`C_1^2`$ it is
$`(\sum_{a<b}(ab))^2`$. In each case only identical
transpositions contribute the identity. The eigenvalue property
is reviewed in [Collins–Matsumoto–Novak](https://doi.org/10.1090/noti2474).
Plancherel weighting results from irreducible multiplicities in the
regular representation.

On the typical event Taylor-expand
$`\log(1-c/L)-\log(1-(c-1)/L)`$ to order four in $`1/L`$.
The remainder sums to $`O_\epsilon(N^{-2})`$: each term is
$`O_\epsilon((1+|c|)^4/L^5)`$ by the mean value theorem applied
to the remainder in the variable $`c`$. Writing
$`\delta=2\log R_L+2m/L`$, one has

```math
\delta=-\frac{2C_1-m}{L^2}
-\frac{2C_2-2C_1+2m/3}{L^3}
-\frac{2C_3-3C_2+2C_1-m/2}{L^4}
+O_\epsilon(N^{-2}).
```

In particular
$`\mathbb E\delta=m/L^2-m(m-1)/L^3+O_\epsilon(N^{-2})`$
on this event and $`\mathbb E\delta^2=O_\epsilon(N^{-2})`$:
use $`\delta=-2C_1/L^2+O_\epsilon(N^{-1})`$ there and
the stated variance of $`C_1`$. Since $`\sup|\delta|=O_\epsilon(N^{-1/2})`$,
expanding the exponential shows that the exact-L count is

```math
\binom NL^2 m!\,e^{-2m/L}
\left[1+\frac m{L^2}-\frac{m^2}{L^3}
+O_\epsilon(N^{-2})\right].
```

## From exact length to the upper tail

Successive hook-free prefactors
$`B_j=\binom Nj^2(N-j)!`$ satisfy $`B_{j+1}/B_j=(N-j)/(j+1)^2`$.
Consequently the sum of exact counts past $`L+1`$ is
$`O_\epsilon(B_LN^{-2})`$ using $`R_j\le1`$.
The count at $`L+1`$ contributes $`m/L^2+O_\epsilon(N^{-2})`$
relative to $`B_Le^{-2m/L}`$; its exponential differs from that
at $`L`$ by a ratio $`1+O_\epsilon(N^{-1})`$. Adding proves the
displayed expansion. In the half-length case Stirling converts
$`(2n)!^2/(n!)^3`$ to $`16^n(n-1)!/\pi`$ with relative correction
$`-1/(4n)`$.
