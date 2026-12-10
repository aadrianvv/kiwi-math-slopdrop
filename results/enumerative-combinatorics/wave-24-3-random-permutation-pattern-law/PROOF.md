> **ID:** `Wave 24.3` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [arXiv:2601.13194 (source preprint withdrawn by authors; retained as problem origin only)](https://arxiv.org/abs/2601.13194)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_03_random_permutation_pattern_law.py`](checks/check_03_random_permutation_pattern_law.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Note: source preprint arXiv:2601.13194 was withdrawn by its authors and is cited as problem origin only.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-24-3.md)

---

# Exact law for the number of patterns in a random permutation

## Statement

For $`\pi\in S_n`$ and $`P\subseteq[n]`$, the *pattern* of $`\pi`$ at $`P`$ is the permutation
of $`[|P|]`$ order-isomorphic to $`(\pi_p)_{p\in P}`$ (classical, i.e. non-consecutive,
occurrences). Let $`X_n(\pi)`$ be the number of distinct patterns of $`\pi`$ over all
$`P\subseteq[n]`$ (all lengths $`0,\dots,n`$; the empty pattern changes $`X_n`$ by one and is
irrelevant after dividing by $`2^n`$), with $`\pi`$ uniform in $`S_n`$. Source:
Borrás-Serrano–Byrne–Godbole–Veimau,
[arXiv:2601.13194v1](https://arxiv.org/abs/2601.13194v1), §4 "Concluding Remarks and
Questions", which asks for $`\lim\mathbb E X_n/2^n`$ (assuming it exists), the variance of
$`X_n`$, its distribution, and a normalization giving a limit law. Version 2 (27 March
2026) withdraws the preprint: "There was a mistake in the last section. The main result
is not true." Its claimed lower bound $`\mathbb E X_n\ge2^{n-1}(1+o(1))`$ is therefore not
used; the questions of §4 are.

**Theorem.** Let $`(Z_{a,b})_{a,b\ge1}`$ be independent Poisson random variables of mean
$`2`$ and $`Y=\prod_{a,b\ge1}(1-2^{-(a+b)})^{Z_{a,b}}\in(0,1]`$. Then $`X_n/2^n\to Y`$ in
distribution, $`\mathbb E X_n\sim e^{-2}2^n`$ and
$`\mathrm{Var}(X_n)\sim(e^{-34/9}-e^{-4})\,4^n`$, with $`e^{-34/9}-e^{-4}=0.0045578\ldots>0`$;
in particular $`X_n/\mathbb E X_n`$ does not concentrate. Here $`Z_{a,b}`$ is the limit of
the number of pairs $`i<j`$ with $`j-i=a`$ and $`|\pi_i-\pi_j|=b`$. §4 below adds the joint
law of the fixed-density counts $`X_{n,\lfloor\alpha n\rfloor}/\binom n{\lfloor\alpha n\rfloor}`$.

**Target.** [Borrás-Serrano–Byrne–Godbole–Veimau (2026), §4](https://arxiv.org/html/2601.13194v1#S4) ask for the normalized expected number of distinct classical (nonconsecutive) patterns and for its variance and limiting distribution. The preprint was [withdrawn](https://arxiv.org/abs/2601.13194) because its main bound was false. We use its questions, not its bound, as the target.

**Theorem (draft).** Let $`X_n`$ be the number of distinct classical permutation patterns, of all lengths, in a uniform random permutation on $`[n]`$. Then

```math
\frac{X_n}{2^n}\xrightarrow{d}
Y=\prod_{a,b\ge1}\left(1-2^{-(a+b)}\right)^{Z_{a,b}},
\qquad Z_{a,b}\ \text{independent Poisson}(2).
```

In particular $`\mathbb E X_n\sim e^{-2}2^n`$ and

```math
\mathrm{Var}(X_n)\sim(e^{-34/9}-e^{-4})\,4^n.
```

Including or excluding the empty pattern changes nothing. The scaled variable does not concentrate around its mean.

## 1. Why all collisions that matter are local

For each pattern choose the lexicographically least list of positions of an occurrence. If $`S`$ is a uniform random subset of positions, independent of the permutation, the conditional probability that S is canonical is $`X_n/2^n`$ when the empty pattern is counted. If $`i<j`$, a subset that includes j and avoids all other positions in

```math
B(i,j)=[i,j]\ \cup\ \pi^{-1}\bigl([\min(\pi_i,\pi_j),\max(\pi_i,\pi_j)]\bigr)
```

has a lexicographically earlier equal-pattern occurrence by replacing j with i. Call this a descending swap. We prove that, with probability $`1-o(1)`$ over the permutation and S, a noncanonical S has a descending swap. In particular, the more complicated equal-pattern occurrences do not affect the limit.

Represent a permutation as the two coordinate rankings of n independent points with independent continuous coordinates, labeled before ordering. Conditional on $`|S|=k`$, we may fix the labels of S and use two independent random total coordinate orders. Given T of the same size, an equal pattern is equivalent to an order-preserving bijection $`f:S\to T`$ in **both** coordinates. If it exists it is unique, because the x-order determines it. Let $`r`$ be the number of nonfixed sources, $`h=k-r`$ the number of fixed anchors, and $`c`$ the number of nontrivial components in the directed graph of f. Since f is injective there are only directed paths and cycles; a nontrivial cycle is incompatible with a linear order preserved by f (iterate an increasing or decreasing comparison). Thus the nonfixed graph is $`c`$ directed paths, with $`r+c`$ nonfixed labels, $`c`$ of which are in $`T\setminus S`$.

In either coordinate, each such path must lie in a single gap of the ordered anchors: its adjacent points have the same comparisons against all anchors. Fix an assignment of the c individually labeled paths to the $`h+1`$ gaps. In a gap containing p paths and q points, there are at most $`\binom qp^2 p!`$ compatible orders of those labels. Indeed choose the positions of starts and of ends; the order-preserving map is then forced as the increasing bijection from nonends to nonstarts. Among realizations of the designated paths on this position set there are at most $`p!`$ assignments of path labels to the resulting components; starting points and directions are already determined. Invalid maps, including those with fixed points, are simply discarded.

Sum over assignments and use $`\binom qp^2\le4^q`$. If the gap occupancies are $`p_0,\dots,p_h`$, there are $`c!/\prod p_i!`$ assignments with those occupancies. Therefore the compatible orders of the nonfixed labels, together with the anchors, number at most

```math
h!\,4^{r+c} c!\binom{h+c}{c}.
```

Divide by $`(h+r+c)!`$. The probability of preserving one coordinate order is at most

```math
4^{r+c}\frac{(h+c)!}{(h+r+c)!}.
```

For $`n/3\le k\le2n/3`$, the $`r`$ factors in the last denominator ratio have product at least $`(n/(6e))^r`$: if $`r\le k/2`$ each factor is at least $`n/6`$; if $`r>k/2`$ the product is at least $`r!\ge(r/e)^r\ge(n/(6e))^r`$. Thus the probability of preserving both independent orders is at most $`(C/n)^{2r}`$ for an absolute C.

For fixed r,c, choose the r moved labels of S, choose c path endpoints from outside S, and list the r moved labels in the order of the c paths (order the selected endpoints by their original labels). Split the list into c nonempty lists. This gives

```math
\binom{k}{r}\binom{n-k}{c}\,r!\binom{r-1}{c-1}
\le 2^r n^{r+c}/c!
```

possible f. Consequently the expected number of compatible maps with parameters r,c is at most $`D^r n^{c-r}/c!`$ for an absolute D, uniformly in the central size range. In the sum over $`r>R`$, the terms with $`c<r/2`$ contribute $`o(1)`$, since they are at most $`r(D/\sqrt n)^r`$ at each r. The terms with $`c\ge r/2`$ are bounded by $`\sum_{r>R}r D^r/\lfloor r/2\rfloor!`$, which tends to zero as R grows. Thus r is tight **over all alternative equal-pattern occurrences**. The binomial size of a uniform S lies in the central range with probability $`1-o(1)`$.

In fact the maps that are not independent single swaps occur with probability $`O(1/n)`$, uniformly in the central size range. For every $`c<r`$ with $`c\ge r/2`$, the expectation bound has an explicit factor $`n^{-1}`$, and the rest sums to at most $`\sum_r rD^r/\lfloor r/2\rfloor!`$. The terms $`c<r/2`$ cannot occur at $`r=1,2`$, and their sum is $`O(n^{-3/2})`$ by the same geometric bound.

For $`c=r`$, the occupancy-composition count in one coordinate in the proof above is $`\binom{h+r}{r}`$, with $`\binom{h+1}{r}`$ compositions occupying distinct gaps. For $`r\le k/2`$, the fraction of these compositions having a repeated gap is at most $`r(r-1)/(h+1)`$: when $`r\le h+1`$, subtract $`\prod_{j=0}^{r-1}(h+1-j)/(h+1+j)`$ from 1 and bound by the sum of the factor deficits; when $`r>h+1`$, the stated bound is already at least one. Restricting one coordinate to repeated-gap compositions therefore inserts a factor $`O(r^2/n)`$ into the expectation bound $`D^r/r!`$ for these maps. The resulting sum is $`O(1/n)`$, and $`r>k/2`$ already has an exponentially small factorial tail. Apply this bound in either coordinate.

All remaining alternative maps are simultaneously disjoint single swaps whose paths occupy distinct anchor gaps in each coordinate. In such a map every single swap is valid relative to all other points of S (fixed anchors and the moved sources in separate gaps). If T is lexicographically earlier, the first differing entry in its increasing position list is smaller; the corresponding single swap is descending. This proves the equivalence needed, with error $`O(1/n)`$ for uniform S because its probability outside the central size range is exponentially small.

## 2. Bounded close pairs

Fix a positive integer R. For $`1\le a,b\le R`$, count pairs $`i<j`$ with $`j-i=a`$ and $`|\pi_i-\pi_j|=b`$. Their count vector converges to independent Poisson variables of mean 2. Here is the joint factorial-moment proof. Fix an ordered list of p required types. For configurations with disjoint endpoints, the possible start-position assignments number $`n^p+O_{p,R}(n^{p-1})`$. Their $`2p`$ distinct endpoint values have $`2^p n^p+O_{p,R}(n^{p-1})`$ assignments: choose the first value of each pair and its sign with the requested gap, excluding out-of-range and coincident values. Divide by the falling factorial $`(n)_{2p}`$. The main contribution is $`2^p+o(1)`$. For repetitions of endpoints, form the graph of position pairs with v vertices and t connected components. There are $`O_{p,R}(n^t)`$ position assignments and $`O_{p,R}(n^t)`$ value assignments by following bounded differences in each component. The probability denominator is $`(n)_v`$, and $`v>2t`$ once there is a component of size at least three. Repeated identical pairs within a type are excluded in factorial moments; across different types they cannot simultaneously satisfy the value-gap conditions. Thus all overlaps have $`O_{p,R}(n^{-1})`$ contribution. This proves the Poisson convergence by factorial moments.

With probability $`1-O_R(n^{-1})`$ all the supports $`B(i,j)`$ for these pairs are mutually disjoint and each has size $`a+b`$. For the size, conditional on the endpoints, at most R interior position indices can map to at most R interior forbidden values; sum the bound $`O_R(1/n)`$ over the expected $`O_R(1)`$ pairs. For disjointness, intersecting horizontal intervals among two pairs give $`O_R(n)`$ position assignments and $`O_R(n^{-2})`$ probability if their endpoints are all distinct; the overlapping-endpoint case is the preceding factorial-moment error bound. By inversion the identical argument treats vertical intervals. Cross-intersections not of either of these forms can only occur at a point not an endpoint of either pair. Conditional on all four endpoint values, any one of the $`O_R(1)`$ interior positions in one horizontal interval maps into the other value interval with probability $`O_R(n^{-1})`$; multiply by the expected $`O_R(1)`$ number of such pairs of pairs. These estimates give the claim.

On that disjoint-support event, independent fair selection of vertices gives

```math
G_{n,R}(\pi):=\Pr_S(\text{no descending swap with }a,b\le R\mid\pi)
=\prod_{a,b\le R}(1-2^{-(a+b)})^{Z_{a,b}(\pi)} .
```

This follows because a descending swap on a support of size $`a+b`$ requires precisely the right endpoint to be selected and all other support vertices to be left out. Therefore $`G_{n,R}`$ has the claimed finite-product limiting law.

## 3. Remove the bound on the pair gaps

For any positive a,b, the expected number of matching pairs of gaps is at most two: it is $`(n-a)2(n-b)/(n(n-1))`$ for $`a,b<n`$, zero otherwise. The support includes both full intervals in one coordinate or its inverse, so it has at least $`1+\max(a,b)`$ points even when those intervals overlap. The unconditional probability a descending swap occurs at some pair with $`\max(a,b)>R`$ is at most

```math
\sum_{\max(a,b)>R} 2\cdot2^{-1-\max(a,b)}=O(R2^{-R}).
```

Consequently the limsup of the mean absolute difference between the conditional canonical probability $`X_n/2^n`$ and $`G_{n,R}`$ is $`O(R2^{-R})`$, by the equivalence in section 1. The finite Poisson products also converge almost surely to the stated positive product: the mean of $`\sum_{a,b}Z_{a,b}2^{-(a+b)}`$ is finite. Bounded Lipschitz test functions, first at fixed R and then as R grows, now give distributional convergence.

All variables lie in [0,1], so their first two moments converge. From the Poisson generating functions,

```math
\mathbb EY=\exp\{-2(\sum_{a\ge1}2^{-a})^2\}=e^{-2},\qquad
\mathbb EY^2=\exp\{-4+2(\sum_{a\ge1}4^{-a})^2\}=e^{-34/9}.
```

The variance constant is positive. ∎

**Prior-art limits and error check.** The 0.5 lower bound is not used or reproved; it is from the withdrawn draft. Adjacent-value bonds are classical (already used for patterns of length $`n-1`$); the decisive new argument here is tightness of all nonfixed mappings at typical subset sizes, reducing every relevant collision to single swaps. Féray's upper bound in the draft is attributed to a personal communication; follow-up publication and repository screening remain essential. Search of the exact source title, Féray coauthorship, the constant, and close-swap keywords did not yet locate an equivalent theorem. Do not claim external verification or certified priority.

**Prior work and what is new (verification campaign, 2026-12).** The problem and the
upper bounds $`\mathbb E X_n\le0.708\cdot2^n`$ (Féray, Permutation Patterns 2025) and
$`\le0.608\cdot2^n`$ (with Godbole) are reported in §4 of the withdrawn
[arXiv:2601.13194v1](https://arxiv.org/abs/2601.13194v1); the limit $`e^{-2}`$ is
consistent with both and refutes the withdrawn lower bound $`2^{n-1}(1+o(1))`$. The
consecutive-pattern analogue is Allen, Cruz Fonseca, Dobbs, Downs, Fokuoh, Godbole et al. ([arXiv:2011.12179](https://arxiv.org/abs/2011.12179))
and Godbole–Swickheimer ([arXiv:2310.14071](https://arxiv.org/abs/2310.14071)), not used here.
Poisson limits for counts of close pairs (the case $`a=b=1`$ is the classical count of
adjacent positions holding adjacent values, asymptotically Poisson of mean 2) and the
method of factorial moments are standard. New here: the reduction of non-canonical
subsets to descending single swaps at typical subset sizes (§1), which yields the exact
Poisson-product limit law, the constant $`e^{-2}`$, the variance coefficient and the
fixed-density joint law. Searches in December 2026 (arXiv listing queries on "distinct
patterns" with "random permutation", author queries for Godbole and Féray, OEIS for the
exact totals $`\sum_\pi X_n(\pi)`$ = 28, 178, 1474, 15224, 189524, web search) found no
corrected version of the source and no equivalent statement.

**Reproducibility.** The proof is computer-free; all bundled computation is
**SANITY-ONLY**: `checks/check_03_random_permutation_pattern_law.py` (small-case checks of
the counting lemmas) and `checks/pattern_law_mc.cpp` (exact $`\mathbb E X_n`$,
$`\mathbb E X_n^2`$ for $`n\le9`$; Monte Carlo up to $`n=20`$ of $`X_n/2^n`$ and of the §1
reduction error, which decays like $`1/n`$). Commands and expected output:
[`checks/REPLAY.md`](checks/REPLAY.md).

## 4. Joint law across fixed sampling densities

Let $`X_{n,k}`$ count only patterns of length k. For any finite list of fixed densities $`0<\alpha_1,\ldots,\alpha_s<1`$, put $`k_j=\lfloor\alpha_j n\rfloor`$. Then jointly,

```math
\left(\frac{X_{n,k_j}}{\binom n{k_j}}\right)_{j=1}^s
\xrightarrow{d}
\left(\prod_{a,b\ge1}
[1-\alpha_j(1-\alpha_j)^{a+b-1}]^{Z_{a,b}}\right)_{j=1}^s ,
```

using the **same** Poisson array in all coordinates. In particular the mean fraction at density $`\alpha`$ tends to $`\exp(-2(1-\alpha)/\alpha)`$. This does not claim a law for short patterns whose density tends to zero.

Indeed, the bounds on mapping tails were uniform across any central interval $`\eta n\le k\le(1-\eta)n`$, with $`6e`$ replaced by $`2e/\eta`$ in the denominator product estimate. Canonical probabilities now use a uniform k-subset. For fixed R the total size of the close-pair supports is tight (by the Poisson count, or its bounded expectation). Conditional on their positions, the occupancy of any M distinct entries is drawing M times without replacement from a population with k ones. Its total variation distance from M independent Bernoulli($`k/n`$) bits is at most $`\binom M2/n`$, by coupling sampling with replacement and without replacement. Thus the finite-product no-swap probability tends to the one with the claimed factors at density $`\alpha`$; all the coordinates share the same close-pair counts of the original permutation. The probability of a descending swap at a specified support of size m equals $`(k/n)(n-k)_{\underline{m-1}}/(n-1)_{\underline{m-1}}`$, with value zero if the numerator has too few failures. It is at most $`(1-\eta/2)^{m-1}`$ for large n, which gives a vanishing uniform tail over $`a,b`$ with $`\max(a,b)>R`$. This handles the truncation and proves the finite-dimensional result. Summing the geometric series of $`\alpha(1-\alpha)^{a+b-1}`$ gives $`(1-\alpha)/\alpha`$.

For two fixed densities $`\alpha,\beta`$, the two normalized counts have a positive limiting covariance: by the Poisson formula, the mixed expectation exceeds the product of means by the factor $`\exp(2\sum_{a,b}p_{ab}(\alpha)p_{ab}(\beta))>1`$, where $`p_{ab}(\alpha)=\alpha(1-\alpha)^{a+b-1}`$. Thus the shared local defects, rather than independent Poisson behavior of the counts, control their bulk joint fluctuations.
