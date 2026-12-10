> **ID:** `Wave 32.5` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2016
> **Target / Source:** Defant (2016), §4 (alpha-comb 321-avoiders)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/alpha_comb_321_asymptotic.py`](checks/alpha_comb_321_asymptotic.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The exact growth rate and asymptotic count of 321-avoiding two-level comb extensions

**Published target.** [Colin Defant, arXiv:1608.03951, §4](https://arxiv.org/abs/1608.03951) asks for the growth constant for 321-avoiding linear extensions of type-$`\alpha`$ combs at fixed tooth length $`t`$, after establishing existence and bounds in Theorem 3.4. This proof determines it for $`t=2`$, the first nontrivial case, and gives a full asymptotic equivalent. It does not answer $`t\ge3`$ or give an exact closed form for every size.

Let $`a_s=A_{321}(K^\alpha_{s,2})`$, the sequence [A234282](https://oeis.org/A234282). Then

```math
a_s\sim \tfrac18\binom{3s}{s}
\sim \frac{\sqrt3}{16\sqrt{\pi s}}\left(\frac{27}{4}\right)^s.
```

In particular the true growth constant for $`t=2`$ is Defant's upper endpoint $`27/4`$. The exact new factor $`1/8`$ comes from independent survival probabilities at the two ends of the order-statistic constraints.

## Defant's exact parametrization and the product measure

Defant's Theorem 3.3 gives the following exact enumeration. For each $`k`$, choose $`J=\{j_1<\cdots<j_k\}\subseteq [s]`$ and $`I=\{i_1<\cdots<i_k\}\subseteq[2s]`$. Count one if and only if for every $`\ell`$

```math
\ell\le i_\ell-j_\ell\le s-1. \qquad (1)
```

Indeed their non-right-to-left-minimum entries are $`s+j_\ell`$ and their positions are $`i_\ell`$. Thus the binomial normalization is exact: $`\sum_k\binom{s}{k}\binom{2s}{k}=\binom{3s}{s}`$. Equivalently, choose $`k`$ with probabilities given by these summands divided by $`\binom{3s}s`$, then choose $`I,J`$ independently uniformly conditional on $`k`$. The ratio in the theorem is the probability of (1). The law of $`k`$ is hypergeometric, the number of draws from a block of size $`2s`$ in an $`s`$-subset of $`[3s]`$; in particular $`k/s\to2/3`$ in probability.

Fix a sequence $`k=k(s)`$ with $`k/s\to2/3`$. Reverse the two selections by writing $`i'_\ell=2s+1-i_{k-\ell+1}`$ and $`j'_\ell=s+1-j_{k-\ell+1}`$. The upper restriction in (1) is exactly $`i'_\ell-j'_\ell\ge1`$. On any fixed windows at the front and back of the arrays underlying $`I,J`$, the occupied locations converge jointly to independent Bernoulli bits with respective parameters $`1/3,2/3`$; this follows by counting fixed inclusion/exclusion patterns via falling factorials. Consequently for any fixed $`L`$ all first $`L`$ and all reversed first $`L`$ interarrival gaps converge jointly to independent geometric gaps with those parameters (support $`1,2,\ldots`$). To justify passing from bounded bit windows to the gaps, make the window length arbitrarily large after fixing $`L`$; the probability of fewer than $`L`$ successes tends to zero by the limiting Bernoulli law.

## Uniform control away from the endpoints

The events for the first $`L`$ gaps capture all constraints up to an error $`O(e^{-cL})`$ uniformly as $`s`$ grows with $`k/s`$ in a sufficiently small fixed neighborhood of $`2/3`$. Here is a general bound used for this step: for the $`\ell`$-th ordered point $`X_\ell`$ of a uniform $`k`$-subset of $`[M]`$, with $`k/M`$ bounded in a closed subinterval of $`(0,1)`$, and a fixed $`\epsilon>0`$,

```math
\Pr\bigl(|X_\ell - (M/k)\ell|>\epsilon\ell+2\bigr)
\le C_\epsilon e^{-c_\epsilon\ell},\qquad 1\le\ell\le k .
```

Each deviation inside $`[1,M]`$ is a corresponding lower or upper deviation for the number of selected points in an initial interval of length $`\lfloor(M/k)\ell\pm\epsilon\ell\rfloor`$ (allowing the displayed rounding slack). This number is hypergeometric, with mean differing from $`\ell`$ by a fixed positive multiple of $`\ell`$, so the usual sampling-without-replacement Chernoff inequalities give the bound. Cutoffs outside the available interval give impossible deviations. This reasoning also applies to the reversed choices, which are uniform by symmetry.

For the forward inequality $`i_\ell-j_\ell\ge\ell`$, the difference of the nominal positions is $`(s/k)\ell`$, eventually at least $`1.4\ell`$. The reversed requirement $`i'_\ell-j'_\ell\ge1`$ has the same nominal difference. Take a small fixed $`\epsilon`$, apply the deviation bounds to both selections, and sum over $`\ell>L`$; this gives the asserted exponentially decreasing tail. Therefore the conditional probability of (1) tends to the product of two independent one-sided survival probabilities. The argument works along *every* deterministic sequence $`k/s\to2/3`$; averaging over the concentrating $`k`$-law gives the same limit for the full ratio.

## Evaluation of the survival probabilities

Let $`X=G_I-G_J`$, with independent geometrically distributed gaps of success probabilities $`1/3`$ and $`2/3`$ respectively. Put $`u=2/3,v=1/3,c=2/7`$. Then

```math
\Pr(X=x)=c u^x\quad(x\ge0),\qquad
\Pr(X=-x)=c v^x\quad(x\ge0),\qquad
\mathbb E[\tau^X]=\frac{2/9}{(1-u\tau)(1-v/\tau)}.
```

The lower boundary of (1) demands that all partial sums of i.i.d. $`Y=X-1`$ be nonnegative starting from zero. The reversed upper boundary demands that all partial sums of i.i.d. $`X`$ be strictly positive starting from zero.

For either increment law $`D=X`$ or $`Y`$, its lower tail on negative values is geometric with ratio $`v`$, and its mean is positive. Let $`\tau\in(v,1)`$ be the nontrivial solution to $`\mathbb E\tau^D=1`$. For the walk of this law starting at a nonnegative reserve $`r`$, the probability of ever becoming negative is

```math
\tau^r\,\frac{\tau-v}{1-v}. \qquad (2)
```

Indeed, at the first negative sum the overshoot below zero, conditional on crossing and on any preceding nonnegative reserve, is a geometric variable $`H\ge1`$ of ratio $`v`$, by memorylessness. The stopped exponential martingale gives $`\tau^r=\Pr(\mathrm{cross})\mathbb E\tau^{-H}`$. For rigor apply it at the minimum of the crossing time and $`N`$; the contribution at time $`N`$ when not yet crossed vanishes by dominated convergence (bounded by 1, and the walk tends to infinity by positive drift). The overshoot contribution converges by monotone convergence and $`\mathbb E\tau^{-H}=(1-v)/(\tau-v)`$.

For $`Y=X-1`$ the adjustment root is $`5/6`$; (2) at zero gives survival $`1/4`$. For $`X`$ the root is $`1/2`$; the strict positive walk first takes a step $`j\ge1`$ and then survives in nonnegative reserve $`j-1`$. Its probability is

```math
\sum_{j\ge1} c u^j\left(1-\tfrac14(1/2)^{j-1}\right)=\tfrac12.
```

Their product is $`1/8`$, as claimed. Stirling gives the second equivalent.

## Prior and cross-checks

Defant's representation, existence of the growth rate, and the upper bound $`27/4`$ are used as prior. The new conclusions are a matching lower growth rate and the full leading constant from the geometric endpoint model. The November 2025 OEIS entry still records only Defant's interval. Targeted searches for the sequence ID, growth rate, exact constant and comb wording, including public proof registries, found no matching answer. The internal ledger found no earlier wave on this target. The tempting separate Yakoubov conjecture for jointly avoiding $`\{231,321\}`$ is **not** counted: Defant 2016 already settles it. Exact independent DP checks reproduce the first 13 published terms and verify the approach to $`1/8`$; the endpoint constants were independently computed as rationals.
