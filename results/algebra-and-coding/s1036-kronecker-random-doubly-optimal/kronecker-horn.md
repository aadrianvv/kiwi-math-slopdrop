# A uniform Kronecker support region for sources of bounded row multiplicity and gap

For a partition $\lambda$ write $w(\lambda)=\lambda_1$, $h(\lambda)=\ell(\lambda)$. Assume each positive row length has multiplicity at most $b$ and each drop between successive rows, including the drop to zero, is at most $b$. Call this condition bounded boundary steps.

**Theorem.** For each fixed $b\ge1$ there is $c_b>0$ such that if $D,\lambda\vdash N$, $D$ satisfies this boundary condition and
$$ \max\{w(\lambda),h(\lambda)\} h(\lambda)^2\le c_b N^2, $$
then $g(D,D,\lambda)>0$. If $D$ is self-conjugate, the shorter of the target's two sides may be taken as $h$. In particular both sides may have order $N^{2/3}$ with sufficiently small constant, uniformly over all such sources. This applies to every staircase-like source of [Li, Definition 5.3](https://arxiv.org/pdf/1811.10967#page=23) with an absolute constant, since being sandwiched between staircases at most three steps apart bounds every row multiplicity and drop by four.

Here is a self-contained argument apart from the standard Horn theorem and elementary Specht theory. It does not use unrestricted Saxl or an assumption of cyclic tensor-product stability.

## 1. A many-factor Littlewood–Richardson box criterion

Suppose partitions $\nu^i$ have heights at most $A$, widths at most $B$, and total size $N$. Let $\lambda\vdash N$ have height $H$ and width $W$. Then
$$ 3AW+2BH\le N\qquad\Longrightarrow\qquad [s_\lambda]\prod_i s_{\nu^i}>0. \tag{1}$$

Indeed $H\ge A$ by $N\le WH$. By the many-factor Horn theorem with saturation ([Fulton, Theorem 17](https://arxiv.org/pdf/math/9908012#page=32)), it suffices to check
$$
 \sum_{j\in S}\lambda_j\le\sum_i\sum_{j\in S_i}\nu^i_j
$$
for $p$-subsets $S,S_i$ of $[H]$, $1\le p<H$, with the following property. For an ordered $p$-subset $(s_1<\cdots<s_p)$ let the associated partition have parts $s_p-p,\ldots,s_1-1$, and let $\alpha(S)$ be its transpose. Then $s_{\alpha(S)}$ occurs in $\prod_i s_{\alpha(S_i)}$ (transpose all labels in the Horn index product). In particular $\operatorname{inv}(S)=|\alpha(S)|=\sum_i\operatorname{inv}(S_i)\le pH$, where $\operatorname{inv}(S)=\sum_j(s_j-j)$.

If $p\le2A$, take any column of $\nu^i$ of height $a$, and put $r=|S_i\cap[a]|$. The $p-r$ selected indices above $a$ numerically have each skipped at least $a-r$ earlier indices. Thus $(p-r)(a-r)\le\operatorname{inv}(S_i)$, so
$$ r(p+A)\ge pa-\operatorname{inv}(S_i). $$
Sum over all columns and all $i$. The right side of the desired Horn inequality is at least $p(N-BH)/(p+A)\ge pW$.

Now suppose $p>2A$. For $T=S^c=(t_1<\cdots<t_{H-p})$ we have $\alpha(S)_j=p+j-t_j$. Every omitted index at most $A$ in an $S_i^c$ therefore contributes a row of length at least $p-A$ in $\alpha(S_i)$. Let the total number of these indices, counting all factors, be $M$. By Littlewood–Richardson dominance $\alpha(S)$ dominates the sorted union of the rows of the $\alpha(S_i)$ (equivalently transpose the usual highest-weight dominance). Hence the first $M$ rows, padded by zeros if needed, have sum at least $M(p-A)$. At least $\lceil M/2\rceil$ of these rows have length at least $p-2A>0$, because the sum of the deficits from $p$ is at most $MA$. In particular for $1\le j\le\lceil M/2\rceil$ we have $t_j\le j+2A$. Consequently
$$
 \sum_{j\in T}\lambda_j
 \ \ge\ \sum_{j=1}^{\lceil M/2\rceil}\lambda_{j+2A}
 \ \ge\ \frac{M}{2H}(N-2AW)\ \ge\ MB.
$$
For the middle bound use the nonincreasing tail after the first $2A$ rows (and $\lceil M/2\rceil\le H-p$). The complementary sum of all the $\nu^i$ is at most $MB$, proving the inequality. This proves (1).

## 2. Narrow cyclic constituents

Let $D_*$ have $a$ rows, all lengths at most $m$, with spread $\Delta$ between longest and shortest. Let $v$ be the unit tensor obtained from two column-alternating polytabloids of shape $D_*$ on the same positions, paired site by site. In each layer the normalized tensor is a product over columns of normalized alternating tensors on the initial basis letters of that column's height, in $(\mathbb C^a)^{\otimes |D_*|}$. In particular the paired letter space has dimension $a^2$. If $a\ge64$ and $a^3\le m$, the position orbit of $v$ contains some constituent of height at most $a^2$ and width at most
$$ 64m/a+2a\Delta . \tag{2}$$

Call a position good if it is in a full column in each layer. There are at most $2a\Delta$ other positions. Let $L=\lceil64m/a\rceil$. For a subset $U$ of $L$ good positions let $\Pi_U$ average all permutations of those positions. We show
$$ \sum_{|U|=L}\langle v,\Pi_U v\rangle<1, $$
the sum restricted to good positions. This implies that the orbit under the group of all good positions contains a type with width $<L$: otherwise the sum of these projections acts with scalar at least one on every occurring type. Indeed the sum is central in that group, and on any type of width at least $L$ some unit vector is fixed by one such symmetric group by ordinary branching, giving the scalar lower bound by positivity. If fewer than $L$ good sites are available the conclusion is immediate. Branching back up through the other positions increases width by at most their number. The height bound follows from the dimension of the paired letter space. This proves (2) given the displayed inequality.

Write the two normalized layers as $v_1,v_2$. For a permutation $\sigma$ of $U$, the matrix coefficient of $v$ is the product of those of $v_1,v_2$. Cauchy–Schwarz over $U,\sigma$ bounds the desired sum by the geometric mean of the corresponding sums for $v_1\otimes v_1$ and $v_2\otimes v_2$ with their sites paired. The layer vectors are real. In either aligned case enlarge the sum to all subsets of the full-column sites of that layer by positivity. These sites now carry independent copies of a unit symmetric determinant tensor
$$
 v_a=\frac{1}{\sqrt{a!}}\sum_{\pi\in S_a}\operatorname{sgn}(\pi)
 \operatorname{SymWord}(e_1\otimes e_{\pi(1)},\ldots,e_a\otimes e_{\pi(a)}),
$$
where $\operatorname{SymWord}$ denotes the normalized sum over all orderings of the indicated distinct letters. Equivalently $v_a$ is the paired product of two unit alternating tensors. For any unit vector $x\in\mathbb C^a\otimes\mathbb C^a$, viewed as a matrix with singular values $\sigma_i$, contracting $r$ of the sites against $x$ has squared norm
$$
 \|(\langle x|^{\otimes r}\otimes I)v_a\|^2
  =\frac{e_r(\sigma_1^2,\ldots,\sigma_a^2)}{\binom ar^2}
  \le \frac{a^{-r}}{\binom ar}. \tag{3}
$$
In fact unitary changes in the two layers only change $v_a$ by a phase, so one may take $x$ diagonal. A prescribed set of $r$ diagonal entries contributes with all $r!$ permutations having equal sign, leaving the normalized pair of alternating tensors on the complementary letters with coefficient $\binom ar^{-1}\prod_{i\text{ chosen}}\sigma_i$. Different complements are orthogonal. The inequality is the elementary symmetric mean bound since $\sum\sigma_i^2=1$.

The projector on symmetric tensors of degree $L$ in dimension $a^2$ equals $\binom{a^2+L-1}{L}$ times the unit-sphere average of the projector on $x^{\otimes L}$, by unitary invariance and trace. For a profile selecting $r_j$ sites of each of the $b_*$ full columns, (3) thus cancels the $\prod_j\binom a{r_j}$ choices of the sites. Summing the profiles, the aligned sum is at most
$$
 \binom{a^2+L-1}{L}\binom{b_*+L-1}{L}\, a^{-L}
 \ \le\
 \left(e^2 (1+a^2/L)(1/a+b_* /(aL))\right)^L<1
$$
since $b_*\le m$, $a^3\le m$, $a\ge64$, $L\ge64m/a$. This proves (2).

## 3. Application

For the given source $D$, set $m=\lceil \sqrt{2bN}\rceil$. Both its height and width are at most $m$: among $H$ rows of multiplicity at most $b$, the $j$th shortest length is at least $j/b$, and transpose for the other side. Both are also at least $N/m$.

For an integer $q\ge64$ with $q\ge b$ and $(3q)^3\le m$, group the rows greedily into bands of at least $q$ rows, not cutting equal lengths and appending the leftover to the last group. For sufficiently large $N$ in terms of $b$ every height $a$ lies in $[q,3q]$, and $\Delta\le ba$. By (2) each reflected band has a constituent of height $\le 9q^2$ and width $\le (64+2b)m/q$. All their inductions occur in the full square by the strict-drop projection in §1 of the companion [*A linear Durfee range for the caret tensor-square conjecture*](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/algebra/caret-linear.md#1-cutting-at-a-strict-drop) (only its cut proof, not cyclic staircase universality, is needed). Thus (1) gives positivity when
$$ 27 q^2 W+2(64+2b)mH/q\le N. \tag{4}$$

When $H\le N/(bm)$ a simpler cut at every distinct row length gives positivity, since each equal-row block supplies its trivial type and its size is at most $bm$, so the target dominates the corresponding list. Assume $H>N/(bm)$. Choose
$$ q=\max(64,b,\lceil 4(64+2b)mH/N\rceil). $$
Then the second term in (4) is at most $N/2$. In this case $q=O_b(H/\sqrt N)$, and $WH^2\le c_b N^2$ implies the first term is at most $N/2$ for a sufficiently small choice of $c_b$. To ensure $(3q)^3\le m$ use the other part of the hypothesis $H^3\le c_b N^2$; substituting this gives $q^3=O_b(c_b\sqrt N)$ and the same sufficiently small constant works. A finite initial range of $N$ can be excluded by further shrinking $c_b$, since $WH\ge N$.

## 4. Prior scope and a separation of sufficient tests

This is ordinary positivity only, not a counting algorithm or a symmetric/exterior splitting. The advance to look for here is the **asymmetric** region for specified, possibly nonstaircase sources, not a first typical-target or balanced-side estimate.

* [Nwabuisi, Hexagon 2612.02414v1, Theorem 1.2](https://hexagonmath.org/pdf/2612.02414v1#page=4) already states deterministic positivity, indeed much more, for triples whose three longest sides have product $\le c_0N^{5/3}$, or whose three exterior areas outside the $\lceil N^{.51}\rceil$ square are each $\le cN^{2/3}$. Take both outer endpoint labels trivial in that theorem. The product condition already gives both target sides up to a small constant times $N^{2/3}$ for any source of longest side $O(\sqrt N)$. Its Theorem 1.1 also gives a density-one Cartesian cube, and Theorem 1.3 gives deterministic output coverage up to any fixed positive margin below side $N$ when **both inputs** lie in a common Plancherel-typical family. This last result is not stated for arbitrary prescribed bounded-step inputs.
* For example, take any growing sequence of Li staircase-like sources, and targets with $\lfloor N^{3/5}\rfloor$ rows, first row $\lfloor N^{3/4}\rfloor$ and all remaining rows as equal as possible. These meet our bound since $3/4+2(3/5)<2$. They fail the stated product window since the source longest side is at least $\sqrt N$ and $1+3/4>5/3$. They have exterior area $N-o(N)$: the square captures at most $O(N^{.51}+N^{.51}N^{.4})$ boxes. Moreover the actual family of inputs used in the two-Plancherel proof [ibid., §6, condition (83) and immediately preceding dimension guard, p. 50](https://hexagonmath.org/pdf/2612.02414v1#page=50) requires $\pi_N(D)\ge e^{-N^{2/3}}$, with $\pi_N(D)=(f^D)^2/N!$. This fails for these sources. Indeed for any sandwich between $\rho_{m-O(1)}$ and $\rho_{m+O(1)}$, the hook-length formula and Stirling give
$$ \log \pi_N(D)=(2-\log 8)N+O(m\log m). $$
To check the estimate, the sum of log hook lengths is $\sum_{u=1}^{m}(m+1-u)\log(2u-1)+O(m\log m)$: away from $O(1)$ outer diagonals each staircase hook of length $2u-1$ changes by $O(1)$, costing $O(1/u)$ per box, and the altered boundary has $O(m)$ boxes. This sum is $N(\log(2m)-3/2)+O(m\log m)$ by Stirling and integral comparison for $\sum u\log u$, with $N=m^2/2+O(m)$. Substitution gives the formula. Thus this example separates the explicit sufficient tests; no assertion about every potential extension of their method is made.
* [Bessenrodt–Bowman–Sutton, Theorems 5.2 and 5.5](https://eprints.whiterose.ac.uk/id/eprint/182698/1/S2330_0000_2021_00070_9.pdf#page=26) supply all 2-height-zero characters and framed staircases respectively as **targets in the staircase source square**. Their Theorem 5.10 is a more general 2-decomposition-number criterion, still at the staircase source. Our ordinary positivity for that exact source is of course subsumed by the full Saxl theorem. The new parameter issue is the uniformity over nonstaircase diagrams, including Li's staircase-like family without assuming that any particular shape is a 2-core. No universal square for all these sources is claimed.
