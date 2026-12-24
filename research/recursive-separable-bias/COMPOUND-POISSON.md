# Near-one finite LIS deficits when the expected number of negative signs is bounded

This is the bounded-sign regime $`nq_n=O(1)`$, distinct from the [finite critical fluctuation](FINITE-STABLE.md).

**Theorem.** Let $`L_{n,1-q_n}`$ be the recursive separable LIS length. If $`n q_n\to\lambda\in[0,\infty)`$, then
```math
 n-L_{n,1-q_n}\ \Longrightarrow\ \sum_{i=1}^{P_\lambda}D_i,
 \qquad P_\lambda\sim\operatorname{Poisson}(\lambda),\qquad
 \Pr(D_i\ge j)=\frac1{2j-1}\quad(j\ge1),
```
where the $`D_i`$'s are independent and independent of $`P_\lambda`$. For $`n q_n=O(1)`$, the mean has the more precise expansion
```math
 \mathbb E(n-L_{n,1-q_n})
 =nq_n\left(\frac12\log n+\frac{\gamma+\log 2-1}{2}\right)+o(1).
```
The factor $`nq_n`$ is retained in this expansion, since $`nq_n-\lambda`$ need not be $`o(1/\log n)`$. The limiting compound-Poisson variable has infinite mean if $`\lambda>0`$; thus there is no convergence of the means to a finite value.

## 1. Priority representation and exact telescoping

Put iid uniform priorities on the $`n-1`$ edges between the ordered positions $`1,\ldots,n`$ and independent negative marks of probability $`q=q_n`$. Recursively split at the largest-priority edge in a block; use direct sum if its sign is positive, and skew sum if negative. The largest edge has uniform location in each block and the relative priority orders and the mark sequences in the two subblocks are independent given the split, giving exactly the recursive separable permutation by [Féray–Rivera-Lopez, Proposition 4.2](https://arxiv.org/abs/2306.04278).

An internal edge $`i`$ has split block extending to the nearest larger priority on each side: if their indices are $`i_\ell<i<i_r`$, with sentinel edges at $`0,n`$ when needed, the child widths are $`i-i_\ell`$ and $`i_r-i`$. This follows from the maximal-priority recursion or induction on the Cartesian tree. Let $`M_i`$ be the minimum of these widths. For $`j\le\min(i,n-i)`$, its tail is exactly
```math
 \Pr(M_i\ge j)=\Pr(\text{each of the }2j-2\text{ nearest neighbor priorities lies below that at }i)
             =\int_0^1 u^{2j-2}\,du=\frac1{2j-1}.
 \tag{1}
```
For $`j>\min(i,n-i)`$ it is zero. The sentinel convention is important here.

At a negative node the score is the maximum of child scores, which is their sum minus their minimum. At a positive node it is their sum. Hence, telescoping over the full tree, the exact deficit $`n-L_{n,1-q}`$ is the sum over negative nodes of the minima of their **actual child scores**. If the subtrees of all the negative nodes are pairwise disjoint, every such child contains only positive signs, and these minima are exactly $`M_i`$.

## 2. Weak limit for a tight number of marks

The number of negative edges has binomial law with parameters $`n-1,q`$, so it converges in law to $`P_\lambda`$. Condition initially on a fixed number $`k`$ of marks. Their locations are a uniform $`k`$-subset of the edges, independently of the priorities. Fix an integer $`W`$. The probability of any marked edge within $`W+1`$ positions of a boundary or two marks within $`2W+1`$ of each other is $`O_k(W/n)`$. Otherwise the radius-$`W`$ priority windows about them are disjoint and iid. Given a marked edge's priority $`u`$, the chance that no larger priority is found on either specified side within $`W`$ neighbors is $`u^W`$; the two-sided failure probability is at most $`2/(W+1)`$ on averaging $`u`$. Thus with conditional probability at least $`1-O_k(W/n)-2k/(W+1)`$, all its negative-node subtrees lie in the separate windows, and the exact deficit is the sum of their width minima.

Extend each of these independent priority windows separately by iid uniforms beyond both ends. The two widths in such an infinite window, conditional on its center priority $`u`$, are independent positive geometrics with parameter $`1-u`$. Their minimum has law $`D`$ by (1) with no boundary truncation. On the previous success event, the finite and infinite minima coincide. This couples the conditional deficit with a sum of $`k`$ iid $`D`$'s, with error tending to zero by first sending $`n\to\infty`$ and then $`W\to\infty`$. Tightness of the mark count allows mixing over $`k`$, proving the compound-Poisson limit.

## 3. Expected loss and the possible effect of nesting

Let $`R=\sum_{i\text{ negative}}M_i`$ be the raw width loss. Exact telescoping and the bound of each child score by its width imply $`n-L\le R`$. At each negative ancestor, the discrepancy between its width minimum and actual-score minimum is at most the sum of the two child deficits, hence at most the sum of raw width losses at its marked strict descendants. Conditional on the priority tree and taking the expectation over marks,
```math
 0\le\mathbb E[R-(n-L)\mid\text{priority tree}]
     \le q^2\sum_i M_i\,\operatorname{depth}(i) .
 \tag{2}
```
Here depth is the count of strict ancestors, so the independent mark probability of each counted ancestor/descendant pair is $`q^2`$.

Deterministically $`\sum_i M_i\le n\log_2 n`$: charge a unit to every leaf in the smaller child at every split, breaking equal widths deterministically. Each leaf can be charged only $`\log_2 n`$ times, because its enclosing block halves at each charge. The expected maximum depth is $`O(\log n)`$. To see the latter without importing a height theorem, for a block of size $`m\ge2`$ the uniform split $`J`$ satisfies
$`\mathbb E[J^2+(m-J)^2]=(2m^2-m)/3\le2m^2/3`$. Treat terminal leaves as having no descendants. At generation $`h`$ the expected sum of all squared block sizes is at most $`n^2(2/3)^h`$. An internal node there forces that sum to be at least four, so the height bound follows by summing the resulting tail estimate. Thus (2) has unconditional bound $`O(q^2 n\log^2 n)=o(1)`$ if $`n q=O(1)`$.

The raw expectation is exact, using (1) and exchanging two finite sums:
```math
 \mathbb E R
 =q\sum_{j=1}^{\lfloor n/2\rfloor}\frac{n-2j+1}{2j-1}
 =nq\sum_{j=1}^{\lfloor n/2\rfloor}\frac1{2j-1}
     -q\lfloor n/2\rfloor .
```
The odd harmonic sum is $`\frac12(\log n+\gamma+\log2)+o(1)`$, proving the claimed mean after the nesting error. This calculation distinguishes the raw jump law from the exact max-selection problem.

## Scope

The model is the recursive separable one, not uniform separable permutations, the Brownian separable permuton, or a bond-percolation root cluster. The integer jump law comes from the smaller child at a negative split, not from deleting a randomly chosen child. This is a separate moving-parameter regime from the finite critical $`q_n\log n\to c\in(0,\infty)`$ theorem; no stable law for all intermediate sequences is asserted.

For the unmarked split tree, the raw total of child-size minima is half of the difference between the Sackin and Colless indices, by their root recurrences. The mean of this tree statistic is therefore prior: see [Blum, François and Janson, Theorem 2](https://www2.math.uu.se/~svantejs/papers/sj180_AAP0203.pdf#page=4) and the exact Colless mean in [Mir and Rosselló, Theorem 1](https://arxiv.org/pdf/1201.3884#page=5). The marked loss and its comparison with the maximizing subsequence are the observables used here.
