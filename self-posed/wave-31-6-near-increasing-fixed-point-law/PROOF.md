> **ID:** `Wave 31.6` · **Category:** Self-Posed Follow-Up
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [Erickson (May 2026), nearly increasing permutations (arXiv:2605.00378)](https://arxiv.org/abs/2605.00378)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/near_increasing_fixed_points.py`](checks/near_increasing_fixed_points.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Source corrected to Erickson May 2026 (arXiv:2605.00378); bogus host segment 2611.00399 removed. Retained scope: distributional fixed-point extension.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The full fixed-point law of a nearly increasing permutation

**Classification:** self-posed distributional extension of Erickson arXiv:2605.00378. His mean question (Problems 1.6–1.7 in v2) was already answered by the [Wallis-limit paper and Lean receipt](https://isitsolved.com/journal/[companion page, not an arXiv ID]/the-wallis-limit-for-fixed-points-in-nearly-increasing); the tableau comparison used below is from that paper. We do not count that mean result or the separate request for exact arbitrary-shape marginal matrices.

Let $`P`$ be a uniform permutation of Robinson–Schensted shape $`(n-m,\mu)`$, for any $`\mu\vdash m`$ with $`\mu_1\le n-m`$, and $`F=\#\{i:P(i)=i\}`$. The conclusions are uniform in the tail shape and therefore also hold conditional just on $`\mathrm{LIS}(P)=n-m`$.

* For fixed $`m\ge1`$, $`F/n`$ converges to a law $`T_m`$ with $`\Pr[T_m\le x]=1-(1-x^2)^m`$, $`0\le x\le1`$. Equivalently $`T_m^2\sim\mathrm{Beta}(1,m)`$. For $`m=0`$ the fraction is identically 1.
* If $`m\to\infty`$, $`m=o(n^{2/3})`$, then $`\sqrt m\,F/n`$ converges in Wasserstein-1 to the law with CDF $`1-e^{-x^2}`$, $`x\ge0`$. In fact for $`1\le m\le n/4`$ the Wasserstein-1 error is $`O(m^{-1}+m^{3/2}/n+m^{1/4}/\sqrt n)`$, with absolute implied constant.
* The discrete proxy in the proof is itself exactly a hypergeometric mixture of binomial laws with a random success parameter whose square is beta. Thus the results describe fluctuations, not just the previously known mean.

## 1. Shape transfer

By Robinson–Schensted, the pair of standard tableaux is independent uniform at fixed shape. Let $`A,B`$ be the labels below the first row in the two tableaux. The first rows are the sorted complements. Let $`D`$ count equal entries in corresponding columns of those first rows. In reverse RS only the $`m`$ deletions of a lower row can edit a first-row entry in place; every first-row deletion otherwise simply reads the current final column. At most $`m`$ column comparisons change and at most $`m`$ fixed points are produced at lower-row deletions. Thus $`|F-D|\le 2m`$, the tableau comparison from the prior Wallis paper.

An unconditioned sampler chooses a uniform $`m`$-subset of labels and an independent uniform standard tableau of $`\mu`$, fills the lower shape by those labels in its given standard ordering, and uses the sorted complement in the first row. Conditioning on column compatibility makes the result uniform. The exact acceptance probability is

```math
\frac{f^{(n-m,\mu)}}{\binom nm f^\mu}
=\prod_{j=1}^{\mu_1}\left(1+\frac{\mu'_j}{n-m-j+1}\right)^{-1}
\ge 1-\frac{m}{n-2m+1}
```

when $`2m\le n`$. The equality is the hook-length formula: hooks below the first row stay the same; the hook in first-row column $`j`$ increases by $`\mu'_j`$. The bound uses $`1-\prod_j(1+a_j)^{-1}\le\sum_j a_j`$. Hence for $`m\le n/4`$ the total variation cost for replacing the two actual below-row label sets by independent uniform $`m`$-subsets is $`O(m/n)`$. This improves the elementary $`O(m^2/n)`$ compatibility bound in the mean paper.

## 2. Exact discrete proxy

In the unconditioned model put $`K=|A\cap B|`$, $`\ell=m-K`$. Conditional on $`K`$, the two exclusive sets together have $`2\ell`$ points, a uniform subset of $`[n]`$, and their order labels form an independent uniform balanced sign word. Equality at an unmarked integer is equivalent to equality of its two ranks in the complements, that is, the prefix sign sum is zero at that integer. The lengths of the $`2\ell+1`$ gaps between the exclusive points, including the end gaps and excluding the points themselves, are uniform among weak compositions of $`N=n-2\ell`$. The common set consists of $`K`$ uniform positions among the $`N`$ nonexclusive positions and is to be deleted.

If the uniform balanced bridge has $`r`$ nonempty excursions between consecutive returns to zero (terminal return included), exactly $`r+1`$ gaps have prefix zero. A uniform weak composition into $`2\ell+1`$ parts is the mixture of multinomial counts of size $`N`$ with a uniform Dirichlet vector: integrating the multinomial mass gives the same constant $`N!(2\ell)!/(N+2\ell)!`$ for every composition. Consequently the sum of those $`r+1`$ gaps has law $`\mathrm{Bin}(N,T)`$ with $`T\sim\mathrm{Beta}(r+1,2\ell-r)`$. Conditional on the count, deleting the uniform $`K`$ positions is hypergeometric thinning, so conditional on $`T`$ the remaining count is $`\mathrm{Bin}(N-K,T)`$. The last assertion follows by taking $`N`$ exchangeable independent Bernoulli trials conditional on $`T`$ and deleting a uniform $`K`$-subset. No assumption of disjoint independent label sets has been made.

A signed excursion of semilength $`j`$ has $`2C_{j-1}`$ possibilities. Hence, writing $`C(z)=1+zC(z)^2`$,

```math
\#\{\text{bridges of semilength }\ell\text{ with }r\text{ excursions}\}
=[z^\ell](2zC(z))^r
=2^r\frac{r}{2\ell-r}\binom{2\ell-r}{\ell-r}.
```

The coefficient identity is the usual Lagrange inversion for powers of $`C`$. Dividing by $`\binom{2\ell}{\ell}`$ and multiplying by the beta density gives the $`r`$-th summand

```math
2\ell\,2^{r-1}\binom{\ell-1}{r-1}x^r(1-x)^{2\ell-r-1}.
```

The binomial theorem sums this to $`2\ell x(1-x^2)^{\ell-1}`$. Thus the exact proxy law conditional on $`K`$ is

```math
D^\circ \mid K\;\sim\;\mathrm{Bin}(n-m-\ell,T_\ell),\qquad
T_\ell=\sqrt{1-\exp(-E/\ell)},\quad E\sim\mathrm{Exp}(1),
```

where the displayed binomial is conditional on its random success parameter. For $`\ell=0`$ use $`T_0=1`$. The variable $`K`$ has the usual hypergeometric law for the intersection of two uniform $`m`$-subsets, and $`\mathbb E K=m^2/n`$.

## 3. Quantitative limits

For fixed $`m`$, $`K=0`$ with probability tending to 1, the binomial fraction converges to its random success parameter, and the two shape-transfer errors vanish. For growing $`m`$, multiply the fraction by $`\sqrt m`$. The shape-transfer cost in Wasserstein-1 is $`O(m^{3/2}/n)`$ by the total variation coupling, the bounded range of the scaled statistic, and the deterministic $`2m`$ error.

The event $`\ell<m/2`$ has probability at most $`2m/n`$ by Markov. It is also harmless in Wasserstein-1 at cost $`O(m^{3/2}/n)`$, since the scaled binomial fraction is at most $`\sqrt m`$ and $`\sqrt E`$ has finite mean independent of $`\ell`$. On $`\ell\ge m/2`$,
$`\mathbb E[T_\ell\mid\ell]\le\mathbb E\sqrt{E/\ell}=O(m^{-1/2})`$. The conditional binomial variance bound then gives mean absolute fluctuation $`O(m^{1/4}/\sqrt n)`$ after scaling. Replacing the nominal size $`n-m-\ell`$ by $`n`$ costs at most $`2m^{3/2}/n`$. Finally

```math
|\sqrt m T_\ell-\sqrt E|
\le C(K/m)\sqrt E + C E^{3/2}/m
```

on $`\ell\ge m/2`$, using $`|\sqrt{1-e^{-z}}-\sqrt z|\le C z^{3/2}`$ for $`z\ge0`$ and the bounded derivative of $`u^{-1/2}`$ for $`u\in[1/2,1]`$. Taking expectations gives $`O(m/n+1/m)`$. This proves the claimed bound and asymptotic. The earlier Wallis mean is recovered by integrating the survival function, $`\int_0^1(1-x^2)^m\,dx=(2m)!!/(2m+1)!!`$; it is not credited here as new.

## Prior scope

The published paper computes hook/2-row/rectangle marginal matrices and asks for arbitrary shapes; this note gives a distribution of the total fixed-point count in the nearly increasing regime, not all entries of those matrices. The prior formalized mean theorem supplies the useful tableau comparison and subset construction. The new steps are the hook-ratio control, handling overlaps without a rare-collision assumption, exact mixed binomial/closed beta law, and the growing-defect Rayleigh regime. Preliminary targeted searches found no identical distributional statement; proof and priority are not independently certified.

**Replay.** checks/near_increasing_fixed_points.py tests all 181,271 subset pairs in its finite parameter grid against the rational beta-mixture masses, and reproduces the deterministic shape transfer and hook ratios on 46,233 permutations in 66 shapes through order 8.
