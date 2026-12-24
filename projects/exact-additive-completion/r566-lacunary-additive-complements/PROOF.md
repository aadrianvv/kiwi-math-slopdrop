# Exact additive complements under superlogarithmic ratio growth

*Research draft. The construction below is independent of any convergence assumption about the distribution of a rotation.*

## Result

Let $`A=\{a_1<a_2<\cdots\}\subseteq\mathbb N`$ start at a positive integer, put $`r_i=a_{i+1}/a_i`$, and write $`A(x)=\#(A\cap[1,x])`$. Suppose that for every fixed $`K>0`$,

```math
  \#\{i\le n:r_i<K\log(2n)\}=o(n).                                      \tag{1}
```

Then there is a single infinite $`B\subseteq\mathbb N`$ for which $`A+B`$ contains all sufficiently large integers and

```math
   A(x)B(x)=x+o(x).
```

In particular $`r_i/\log(2i)\to\infty`$ suffices, even if required only off a set of indices of natural density zero. Indeed, after removing the exceptional indices and $`i<\sqrt n`$, the ratio of the two logarithms is bounded below by a positive constant. No uniform lower bound away from 1 on the omitted ratios is needed.

There is also a quantitative result. If for fixed $`c,\gamma>0`$ one has $`r_i\ge c i^\gamma`$ eventually, then $`B`$ can be chosen so that, for $`k=A(x)`$,

```math
    -O(1)\le A(x)B(x)-x\ll_{A,c,\gamma}
       x\left(\frac{\log(2k)}{k^\gamma}\right)^{1/(1+\gamma)}.              \tag{2}
```

This includes $`a_i=i!`$ with relative error $`O(\sqrt{\log(2k)/k})`$ and all sublinear powers $`\gamma>0`$. For $`a_i=(2i)!`$ the exponent of $`k`$ is $`-2/3`$, up to logarithms. For $`r_i\ge c i\log(2i)`$ the argument gives $`O(x/\sqrt{k})`$, hence applies to the primorial by the standard estimate for the $`i`$th prime. For $`r_i\ge c e^{c i}`$ it gives $`O(x\log(2k)/k)`$, including $`a_i=2^{i^2}`$. For this last example, the order already follows from Chen–Fang, Corollary 1.6; it is included only to illustrate the method. These are upper bounds, not asserted sharp.

## 1. A robust finite tiling

Let $`t_1<\cdots<t_m`$ be positive integers with successive ratios at least $`R>1`$, $`m\ge2`$. For any nonempty finite interval $`J`$ of consecutive integers and $`T=t_m`$, one can cover $`J`$ by $`\{t_i\}+D`$, where

```math
 D\subseteq [\min J-T,\max J],\qquad
 |D|\le\frac{|J|+T}{m}\exp\left(\frac{4(1+\lfloor\log_2 m\rfloor)}{R-1}\right). \tag{3}
```

First choose $`d=1+\lfloor\log_2m\rfloor`$, so $`m=\sum_{j=0}^{d-1}b_j2^j`$ with $`b_j\in\{0,1\}`$. Let $`M`$ be the integer $`d`$-by-$`d`$ matrix with first $`d-1`$ rows $`2e_j-e_{j+1}`$ ($`1\le j<d`$) and last row $`(b_0,\ldots,b_{d-1})`$. Expanding by the last row gives $`\det M=m`$. Writing $`s_j`$ for the absolute row sums, $`\sum_j s_j\le4d`$.

In the torus $`\mathbb T^d`$ the kernel $`H`$ of $`M`$ has $`m`$ points (by the lattice index formula). The image $`F`$ of $`M^{-1}[-1/2,1/2]^d`$ tiles by these $`m`$ translates, up to common boundaries. In particular, every $`u`$ has $`u-h\in F`$ for some $`h\in H`$: subtract the nearest integer vector to $`M\tilde u`$ after lifting, then apply $`M^{-1}`$.

List the points as $`h_1,\ldots,h_m`$. Choose $`\theta\in\mathbb R^d`$ with

```math
  t_i\theta\equiv h_i+v_i\pmod{\mathbb Z^d},\qquad
  \|v_i\|_\infty\le\eta:=1/[2(R-1)].
```

For this, start at $`\theta_0=0`$ and at step $`i`$ move by at most $`1/(2t_i)`$ in each coordinate so as to hit $`h_i`$ exactly. Subsequent changes affect this hit by at most $`\sum_{\ell>i}t_i/(2t_\ell)\le\eta`$.

Let $`F^+`$ be the torus image of
$`M^{-1}\prod_{j=1}^d[-1/2-\eta s_j,1/2+\eta s_j]`$. It contains every $`F-v_i`$. Its Haar measure is at most

```math
 \frac1m\prod_{j=1}^d(1+2\eta s_j)\le\frac1m\exp(4d/(R-1)).
```

This remains an upper bound when the enlarged cell wraps or overlaps itself. Thus the translates $`t_i\theta+F^+`$ cover the torus. For a common shift $`z\in\mathbb T^d`$, take precisely those $`b\in[\min J-T,\max J]`$ for which $`b\theta-z\in F^+`$. Each $`n\in J`$ is covered, since $`n\theta-z\in t_i\theta+F^+`$ yields such a $`b=n-t_i`$. Averaging over $`z`$ gives (3). There is no need for rational independence or a discrepancy estimate.

## 2. Patching the blocks

For each integer $`u`$ sufficiently large put $`X=2^u`$, $`n=A(2X)`$, $`T_X=\lfloor X/n^4\rfloor`$. Partition the integers in $`[X,2X)`$ into $`n`$ successive intervals whose lengths differ by at most one. The estimates below ensure $`n=O(\log X)`$, so these intervals are nonempty and $`T_X\ge1`$ eventually.

Choose thresholds $`R_n`$ with $`R_n/\log(2n)\to\infty`$ and
$`E_n=\#\{i\le n:r_i<R_n\}=o(n)`$, by a diagonal choice in (1). From $`a_i\le T_X`$ keep those with $`r_i\ge R_n`$. Any two successive retained terms have ratio at least $`R_n`$, since the earlier one has that property relative even to its immediate successor in the full sequence.

To see how many terms are available, note first that all but $`o(n)`$ of the first $`n`$ ratios are at least 2. Thus $`a_n\ge 2^{n-1-o(n)}`$ and, on any multiplicative interval $`(Y,Z]`$ containing only terms of index $`\le m`$, the number of terms is at most

```math
 1+\log_2(Z/Y)+\#\{i\le m:r_i<2\}.                                     \tag{4}
```

Indeed the product of the internal ratios is at most $`Z/Y`$. Consequently the number $`m_X`$ retained is
$`n-O(E_n+\log(2n))\sim n`$. For each block $`J`$ in this dyadic interval apply (3) to these terms and take the union of the resulting $`D`$ over all blocks and all sufficiently large dyadic intervals to form $`B`$. The sets $`D`$ are positive and give the required coverage.

Here is the count for an arbitrary cutoff $`x`$, not just dyadic endpoints. Put $`k=A(x)`$. Contributions from $`X<x/k^3`$ are contained in $`[1,2x/k^3]`$ and thus together cost at most $`2x/k^3`$. For $`X\ge 2x`$ there are no contributions since $`X-T_X>x`$ eventually. Throughout $`x/k^3\le X<2x`$, (4) implies $`A(4x)\sim k`$ and $`n\sim k`$ uniformly. To justify the first relation use (4) with $`m=A(4x)`$ and $`Y=x`$, $`Z=4x`$, which gives $`m-k\le3+o(m)`$. The second follows using $`Y=x/k^3`$, $`Z=4x`$. It follows that $`m_X\sim k`$ uniformly, and (3) bounds the contribution from each relevant block by $`(1+o(1))(|J|+T_X)/k`$.

Only blocks with $`\min J\le x+T_X`$ need be counted. Their combined lengths are at most $`x+O(x/k+1)`$, since they are disjoint, their lengths are at most $`2x/n+1=O(x/k)`$, and $`\max T_X=O(x/k^4)`$ in the relevant range. The sum of their padding lengths is at most $`\sum_X nT_X\ll x/k^3`$, by the geometric series over dyadic $`X`$. Thus $`B(x)\le (1+o(1))x/k`$. Eventual coverage gives the reverse inequality $`kB(x)\ge\lfloor x\rfloor-O(1)`$. Since $`k=O(\log x)`$, the set $`B`$ is infinite.

## 3. Rates

For $`r_i\ge c i^\gamma`$ eventually, take
$`h_n=\lceil(n\log(2n))^{1/(1+\gamma)}\rceil`$ and $`R_n=c h_n^\gamma`$.
Then $`E_n=O(h_n)`$ and $`d/(R_n-1)=O(h_n/n)`$. In (4) the exceptional count for the threshold 2 is now bounded, so throughout the relevant range $`n=k+O(\log(2k))`$. All block costs thus have relative error $`O(h_k/k)`$, dominating the endpoint and padding losses. This proves (2). For $`r_i\ge c i\log(2i)`$ use $`h_n=\lceil\sqrt n\rceil`$ and $`R_n=c h_n\log(2h_n)`$. For $`r_i\ge c e^{ci}`$ use $`h_n=\lceil 2c^{-1}\log(2n)\rceil`$ and $`R_n=c e^{ch_n}`$. The same estimates give the other two rates.

## Scope and prior work

- Ruzsa, [*Additive Completion of Lacunary Sequences*](https://doi.org/10.1007/s004930100025), Combinatorica 21 (2001), 279–291. The sufficient rapid-growth hypothesis $`a_{i+1}/(ia_i)\to\infty`$ is explicitly recorded in Chen–Fang's 2024 [Theorem B, p. 1208](https://artefacts-discovery.researcher.life/full_text/DA-2/3b/3ba6adecd9903825b0b373260663d2f8/full_text/1aba928ba67ec5a151664e6ca6729e4b.pdf#page=2) and their 2026 Theorem E. Special geometric sequences, including powers of 2, are separate prior results, not covered by (1).
- Y.-G. Chen and J.-H. Fang, [*On exact additive complements*](https://impan.pl/shop/en/publication/transaction/download/product/116615), Acta Arithmetica, [DOI](https://doi.org/10.4064/aa260128-13-10), online 23 November 2026, Theorem E, Theorem 1.1, Remark 1.2, Corollaries 1.3–1.6, and Lemma 2.1. Their scalar phase targeting is prior. The point here is the logarithmic-dimensional cell of *exactly* the required index with total row norm $`O(\log m)`$, then a local translation average.
- There is an elementary obstruction to Problem 1.8 in the same [paper, p. 4](https://impan.pl/shop/en/publication/transaction/download/product/116615#page=4). At $`x=a_i`$, coverage up to $`a_i-1`$ implies $`(i-1)B(a_i)\ge a_i-O(1)`$. Thus $`iB(a_i)-a_i\ge a_i/(i-1)-O(1)`$. Since $`i=a_i^{o(1)}`$ in all their examples, a uniform upper error $`x^\delta`$ with $`\delta<1`$ is impossible. The obstruction is also implicit in the previously known Ruzsa lower bound ([2017 paper](https://arxiv.org/abs/1510.00812)). It is **not** a separate novelty claim.
- No claim is made here for arbitrary bounded ratios or even for every sequence with $`r_i\to\infty`$. This is a sufficient criterion, not a classification.

The prior-art screen is bounded. The 2001 full article was not available through the publisher preview; the stated prior theorem was checked in both later full papers, including the rendered 2024 denominator. No assertion of priority for every individual example is made.
