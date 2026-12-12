> **ID:** `Wave 44.4` · **Category:** Result on Externally Posed Problem
> **Field:** Analysis, probability and optimization · **Source Year:** 2014
> **Target / Source:** [MathOverflow 166303](https://mathoverflow.net/q/166303)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Prior open-math-agents Lean proof does finite exact computation; retained scope is the general covariance formula by gcd/overlap.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-44-4.md)

---

# Exact covariance and uniform concentration for powers in random words

**Answer to [Kjos-Hanssen's 2014 question](https://mathoverflow.net/questions/166303/covariance-matrix-for-number-of-powers-in-a-word).** Let O_k count all occurrences of kth powers (allowing nonprimitive roots), in an IID uniform q-letter word of length n, with k,ℓ,q≥2. For intervals I,J of lengths kd, ℓe with root lengths d,e, let h=|I∩J| and g=gcd(d,e). The covariance of the two occurrence indicators equals

```math
q^{-[(k-1)d+(\ell-1)e]} [q^{(h-d-e+g)_+}-1].
```

Summing over intervals gives every entry of the covariance matrix for arbitrary n,k,ℓ and alphabet size. There is also a universal bound

```math
\begin{aligned} \mathrm{Var}(O_k) &\le 26\,\mathbb{E}[O_k],\\ 0 \le \mathrm{Cov}(O_k,O_\ell) &\le 26\sqrt{\mathbb{E}[O_k]\,\mathbb{E}[O_\ell]}. \end{aligned}
```

The exponent-one count is the deterministic n(n+1)/2. For fixed k,ℓ,q≥2 both means and covariance grow linearly in n (the covariance coefficient is strictly positive), so covariance is not little-o of either mean. It is small relative to their product, and relative fluctuations vanish whenever the mean diverges. For fixed q and k,n−k→∞, there is the sharp large-k ratio Var O_k/E O_k→1+2/(q−1).

**Conventions and source.** An occurrence of a $`k`$th power is a pair (start $`s`$, root
length $`d\ge1`$) with $`kd\le n`$ and $`w_{s+i}=w_{s+i+d}`$ for $`0\le i<(k-1)d`$; roots need not
be primitive, so e.g. $`0000`$ contains three square occurrences of root length 1 and one of
root length 2. This is the source's convention: the formula reproduces Kjos-Hanssen's
matrices $`\Sigma_2,\Sigma_3,\Sigma_4`$ exactly. The source (MO 166303, 15 May 2014) asks, for
$`q=2`$, whether the entries of $`\Sigma_n`$ are "rather small compared to the means
$`\mathbb E(O_k)`$". The answer given here is: covariances are nonnegative, at most 26 times
(the geometric mean of) the means, but of the same linear order as the means for fixed
exponents, and small relative to their product.

## Exact overlap count

Before the two intervals overlap, the kth-power condition on I leaves d freely chosen letters, indexed by residue modulo d relative to its start. The other interval leaves e. Build a bipartite graph on these d+e choices, putting one edge per shared position, with parallel edges allowed. A shared position identifies the letters at the edge's endpoints. If this graph has C components, including isolated vertices, there are q^C assignments on the union of length kd+ℓe−h. Thus the joint probability is the product of the two marginals times q^δ, where δ=h−d−e+C is the cycle rank of the graph.

The rank depends only on h and d,e, since shifting the origins only relabels partite vertices. We show the first T=d+e−g consecutive positions give a forest with g connected components, all indexed by the residue modulo g. This is the usual sharp Fine–Wilf overlap length; here is a direct proof. Assume d≤e and number the shared positions 0,…,T−1. Collapse positions congruent modulo d. Equality modulo e identifies the d-residue i with i+e mod d for each i=0,…,d−g−1, because both positions i and i+e occur. On residues modulo d, the full shift by e is a disjoint union of g directed cycles; the omitted g starts d−g,…,d−1 contain exactly one in each cycle. Hence the remaining identifications connect each residue class modulo g. Every node on each side is touched since T≥max(d,e), so the bipartite graph has at most g components. It has at least g because its edges preserve residues modulo g. With exactly T edges and d+e nodes the resulting graph is a forest.

For h<T, its edge set is a prefix of a relabeled copy of that forest, so δ=0. For h>T, all additional edges stay inside the g components, so each adds one to δ. This proves δ=(h−T)_+, hence the covariance identity, including nested or disjoint intervals and d=e.

## Uniform variance bound

Use the identity with ℓ=k. By symmetry, sum over e≥d and multiply by two for an upper bound. Fix the shorter interval I of length kd. Put j=e−d. For shifts of the longer interval J of length ke, the deficit r=kd−h is zero on exactly kj+1 shifts on the integer line; each positive r<kd occurs on at most two shifts. When δ>0, the joint probability equals q^{-ke+g-r}. Ignoring endpoints outside the word, dropping the subtracted marginal product, and including all nonnegative r therefore gives

```math
\sum_J \mathrm{Cov}(I,J) \le q^{-ke+g} (kj+1+2/(q-1)) \\
\le q^{-(k-1)e-j}(kj+3).
```

There are at most M=n−k+1 choices of I (assume k≤n); E O_k≥M x with x=q^{−(k−1)} by using d=1 alone. Enlarging the sum to all e≥d≥1 yields

```math
\mathrm{Var} O_k/(M x) \le 2 \sum_{e \ge 1} x^{e-1} \sum_{j=0}^{e-1} q^{-j} (kj+3) \\
\le 2 [3 +(2k+6)x/(1-x)] \le 26.
```

In the second line, e=1 contributes 3, and one uses Σ_{j≥0}2^{−j}=2 and Σ_{j≥0}j2^{−j}=2. The last bound follows from x/(1−x)≤1 and k x/(1−x)≤k/(2^{k−1}−1)≤2. Cauchy–Schwarz and the nonnegative exact overlap formula give the stated entrywise bound. In particular Chebyshev gives P(|O_k−E O_k|≥α E O_k)≤26/(α²E O_k) for all k and n with positive mean.

For fixed k,ℓ,q, sum the covariance formula over relative starts at each d,e. The sum divided by n tends to the infinite shift sum with constant C_{k,ℓ,q}. Its convergence follows from joint probability ≤sqrt(q^{−(k−1)d} q^{−(ℓ−1)e}) and at most kd+ℓe relevant shifts. The error in replacing the number of admissible translations of any such shift by n is bounded by kd+ℓe, also when the relevant intervals exceed the word. The same convergent majorant with one additional linear factor therefore gives Cov=n C_{k,ℓ,q}+O_{k,ℓ,q}(1). The term d=e=1 with the two starts equal proves C>0. Similarly E O_k = Σ_{d≤n/k}(n−kd+1)q^{−(k−1)d}=n/(q^{k−1}−1)+O_{k,q}(1).

For the sharp large-k statement, the proof above bounds the total variance contribution from max(d,e)≥2 by O(M k x²) as k→∞. All terms with d=e=1 have exact sum

```math
M(x-x^2) + 2 \sum_{r=1}^{\min(k-2,M-1)}(M-r)(x q^{-r}-x^2).
```

After dividing by Mx, the subtracted contributions are O(kx). When M,k→∞, the remaining geometric sum converges to 1+2/(q−1). The higher-period mean is bounded by Mx²/(1−x), proving the claim.

## Scope and prior

The source asks specifically how covariance compares with the means and gives small matrices only. [Left to Solve PR 207665](https://github.com/lefttosolve2/open-math-agents/pull/207665) formalizes the n≤4 matrices, as the [exact Lean statement](https://lefttosolve.com/p/mo-166303) shows (Lean-accepted 7 December 2026). That finite verification is prior. The classical overlap-connectivity fact is Fine–Wilf, proved directly here; no priority is claimed for it or for linearity of expectation. Searches for the source ID, exact power covariance, and gcd/Fine–Wilf overlaps found related occurrence-count literature and the small formal checks, not the general covariance law or the stated uniform variance result. Priority is provisional.

## Two distributional consequences (same counting problem, no extra slot)

**Fixed exponents.** For any fixed finite list k_1,…,k_r, the centered count vector divided by √n converges to a centered Gaussian with covariance matrix (C_{k_i,k_j,q}), allowing singularity. For a fixed root cutoff D, each count is the sum of translates of a bounded window statistic using at most D max k_i letters. Apart from O(1) boundary sites this is a stationary finite-dependent sequence. For each linear combination, partition sites into blocks of length floor(n^(1/4)), dropping windows at the ends of blocks to make their sums independent. The dropped variance is O(n^(3/4)) for fixed D; the remaining independent block sums are bounded by O(n^(1/4)), so the Lindeberg condition holds at √n scale. Their variance divided by n tends to the finite shift sum for the truncated combination. If that sum is zero the centered truncated variable tends to zero by its second moment; otherwise the CLT applies. For the centered omitted part, the exact overlap formula and the bound covariance ≤joint probability ≤sqrt(p_d p_e) show its variance divided by n is bounded by the tail of a convergent exponential sum in d,e>D, uniformly in n. This tends to zero as D→∞. Truncated covariances converge by the same majorant. Pass to the limit in the characteristic functions and use the linear-combination criterion.

**Rare exponents.** Fix q, write p=1/q, θ=1−p, and suppose k→∞ with n p^(k−1)→λ∈[0,∞). Then O_k converges to a compound Poisson law with intensity θλ and marks Geometric(θ) on {1,2,…}. Indeed the expected number of k-powers with root length ≥2 is at most n p^(2(k−1))/(1−p^(k−1))→0. For root length 1, use the indicators of equality of adjacent letters. These are IID Bernoulli(p): conditioned on all previous letters, the next match has probability p, constant regardless of that history. Thus the remaining statistic counts overlapping windows of k−1 consecutive Bernoulli successes, i.e. classical rare clumps of runs (see [Compound Poisson approximation](https://doi.org/10.1214/22-PS8)).

For a direct derivation, let L=k−1. A success run of length L+j−1 gives j windows, and an interior run starts at i with probability θ² p^(L+j−1) when both delimiting failures are required. For finitely many fixed j, the counts of these marked run starts have joint factorial moments tending to independent Poisson means θ²λ p^(j−1): tuples of well-separated potential starts are independent; nearby distinct starts either conflict, or require disjoint sets of at least L successes per start, so an r-tuple has joint probability at most p^(rL). There are O_r(n^(r−1)(L+J)) nearby tuples for marks j≤J, whose contribution vanishes for λ>0 since then L=O(log n). For λ=0 the result follows directly from the first moment. Boundary runs reaching length L occur with probability ≤2p^L. For fixed J, the expected number of marks j>J is at most (nθ+1)p^(L+J) (with an endpoint correction bounded by another p^L). Hence the marked tails can be removed uniformly as J→∞. The independent Poisson means sum to θλ, and their normalized mark weights are θp^(j−1), proving the law. This uses a classical Bernoulli run limit; the additional observation is that all other root lengths vanish in the actual word-power count.

## Prior work and what is new

- The mean $`\mathbb E O_k=\sum_{d\le n/k}(n-kd+1)q^{-(k-1)d}\sim n/(q^{k-1}-1)`$ is
  Kjos-Hanssen's own answer to [MO 160202](https://mathoverflow.net/a/160216) (2014, binary
  case), referred to in the source question.
- The overlap-connectivity fact ($`d+e-\gcd(d,e)`$ consecutive shared positions force period
  $`\gcd(d,e)`$, and this length is sharp) is the theorem of Fine and Wilf, "Uniqueness
  theorems for periodic functions", Proc. AMS 16 (1965) 109–114; the bipartite-graph cycle-rank
  reading of it is a standard reformulation.
- The fixed-exponent Gaussian limit is the central limit theorem for finitely dependent
  stationary sequences (Hoeffding and Robbins, Duke Math. J. 15 (1948)) plus a truncation; the
  rare-exponent limit is the classical compound Poisson (Pólya–Aeppli) limit for overlapping
  success runs, surveyed in Čekanavičius and Novak, Probab. Surveys 19 (2022) 271–350.
- The $`n\le4`$ matrices are the source's own computation, formalized in Lean by the Left to
  Solve pull request above.

Searches (December 2026; arXiv, Zenodo, MathOverflow/Math.SE, web; queries in the review
report) found no paper or note with the exact covariance law for power occurrences or with a
uniform variance-to-mean bound. What this writeup adds: the closed-form indicator covariance
$`q^{-[(k-1)d+(\ell-1)e]}[q^{(h-d-e+g)_+}-1]`$ for all $`n,k,\ell,q`$, the uniform bounds
$`\mathrm{Var}\,O_k\le26\,\mathbb E O_k`$ and $`0\le\mathrm{Cov}\le26\sqrt{\mathbb E O_k\mathbb E O_\ell}`$,
the large-$`k`$ ratio $`1+2/(q-1)`$, and the observation that only root length 1 matters in
the rare-exponent regime.

## Reproducibility

The proof uses no computation and none is bundled. During the review the covariance formula
was compared with brute-force enumeration (exact rationals) for $`q=2`$, $`2\le n\le8`$ and
$`q=3`$, $`2\le n\le6`$, all exponent pairs: all entries agree, including the source's
$`\Sigma_4=\frac1{64}(60,40,18;32,12;7)`$ (scratch check, not bundled; SANITY-ONLY).
