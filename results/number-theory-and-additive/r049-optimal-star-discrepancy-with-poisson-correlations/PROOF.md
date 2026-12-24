# The optimal star discrepancy constant survives all Poisson correlations

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r049.md)

The target is [Tan, Zhang and Zhou, Open Problem 6.1](https://arxiv.org/pdf/2611.06041v2#page=17). Their Theorem 1.1 obtains the optimal **order** by nested random samples and suitable ordering. Here we retain the **constant** of an arbitrary input sequence as an upper bound, even imposing all fixed correlation orders simultaneously. The numerical value of the optimal constant remains unknown.

For a sequence $`x`$ in $`[0,1)`$ put

```math
E_N(x,t)=\#\{n\le N:x_n<t\}-Nt,\qquad
D_N(x)=\sup_{0\le t\le1}|E_N(x,t)|=N D_N^*(x).
```

**Theorem.** For any $`x`$ with $`D_N(x)=O(\log N)`$ there is a sequence $`y`$ with

```math
D_N(y)\le D_N(x)+o(\log N)
```

and, for each fixed $`r\ge2`$ and bounded axis-parallel box $`B\subset\mathbb R^{r-1}`$,

```math
\frac1N\#\left\{i_1,\ldots,i_r\le N\ \text{distinct}:
  (N\langle y_{i_a}-y_{i_1}\rangle)_{a=2}^r\in B\right\}
\longrightarrow |B|.
```

Here $`\langle u\rangle`$ is the representative modulo one in $`[-1/2,1/2)`$. In particular $`r=2`$, $`B=[-s,s]`$ gives PPC. Taking infima of $`\limsup D_N/\log N`$ proves $`c^*_{\rm PPC}=c^*`$, with the same conclusion for all orders. We only need inputs with finite limsup since such sequences exist, for instance the binary van der Corput sequence. The result is an equality of infima, not an assertion that a minimizer exists.

The key is to separate two tasks. We follow the input exactly on a coarse grid. At each refinement, the count at a new midpoint has to change from approximately the average of its neighbors to the input's exact count. We interpolate **per arrival in its parent cell**, ensuring that the resulting integer count always moves by zero or one. Fine-scale randomization then costs only a lower-order discrepancy term.

## Stages and candidate points

Write $`L_k=\lfloor\exp(k^{1/3})\rfloor`$, $`N_k=2^k L_k`$. A level $`k`$ cell is a half-open dyadic interval of length $`2^{-k}`$. In stage $`k`$ we append points with indices $`N_{k-1}<n\le N_k`$. The invariant at its end is exact agreement with the input in every level $`k`$ cell. Start at a fixed large $`k_0`$ with any $`N_{k_0}`$ points satisfying the invariant. All constants may depend on $`x`$.

During stage $`k`$ the parent (level $`k-1`$) of $`y_n`$ must be the parent of $`x_n`$. Thus the input and output agree at parent boundaries for every prefix in this stage. In each parent we may choose either half at successive arrivals, subject to the end counts. Indeed each old parent count is $`L_{k-1}+O(k)`$, less than either child's target $`L_k+O(k)`$ because $`L_k-L_{k-1}\gg L_k/k^{2/3}`$. Hence a feasible schedule always exists. We specify the schedule below.

Inside each chosen child $`I`$ use the next point from a list of $`2L_k`$ independent candidates in $`I`$, enough by the final target bound. Divide $`I`$ into $`M_k`$ equal strata, where $`M_k`$ is the largest power of two at most $`L_k/k^{1/4}`$. Candidate number $`j+1`$, starting with $`j=0`$, is uniform in the stratum whose zero-based index is obtained by reversing the $`\log_2 M_k`$ low bits of $`j`$. All candidate variables in all lists and stages are independent.

Each prefix of any such list has discrepancy $`O(k^{1/3})`$ relative to its own size times normalized length inside $`I`$, for every subinterval of $`I`$. Indeed a dyadic block of consecutive strata contains either rounding of its expected count since its indices correspond to one residue class modulo a power of two. A prefix of strata uses $`O(\log M_k+1)`$ such blocks, and a partial stratum contains $`O(k^{1/4})`$ points. This proves the bound by subtraction.

## A uniform estimate for old points

Almost surely, for all large $`k`$, each level $`k`$ cell contains $`O(k/\log k)`$ candidates from all stages $`j\le k-\lceil4k^{1/3}\rceil`$ combined. In fact the sum of the densities of the full candidate lists at stage $`j`$ is everywhere $`O(N_j)`$, by the number in each stratum. Thus the mean in any such cell is at most

```math
C2^{-k}\sum_{j\le k-\lceil4k^{1/3}\rceil}N_j=O(1).
```

For independent indicators of total mean at most $`C'`$, the probability of at least $`m`$ successes is at most $`(eC'/m)^m`$. Take $`m=\lceil 4k/\log k\rceil`$, sum over $`2^k`$ cells and apply Borel–Cantelli. The finite initial points cost $`O(1)`$.

The most recent $`O(k^{1/3})`$ stages have total prefix error $`O(k^{2/3})`$.

Consequently, uniformly in the schedule and time during stage $`k`$ (including the beginning), inside any level $`k`$ cell the output count in each subinterval equals its proportional share of the cell count up to $`o(k)`$. Indeed each recent stage contributes one list prefix in the ancestor containing the cell. Subtract the estimate for the cell, multiplied by the subinterval's relative length, from the estimate for the subinterval. Old points cost $`O(k/\log k)`$. In particular at the beginning of stage $`k`$, applying the conclusion for $`k-1`$, each parent's old left count differs from half its old total by $`o(k)`$.

## The schedule

In a parent with $`J`$ arrivals let $`T_j`$ and $`A_j`$ be the input total and input left count after $`j`$ arrivals, $`0\le j\le J`$. Thus $`T_j=T_0+j`$, $`A_{j+1}-A_j\in\{0,1\}`$, and $`d_j=A_j-T_j/2=O(k)`$ by the input discrepancy. Write the old output left count as $`T_0/2+b`$, so $`b=o(k)`$ uniformly almost surely. Set $`p_j=(1-1/k^2)^j`$ and prescribe the nearest integer to

```math
F_j=A_j+p_j(b-d_j)
```

with fixed half-up rounding. This starts exactly at the old count. At the end $`J=2L_k-L_{k-1}+O(k)\gg L_k`$, so $`p_J|b-d_J|<1/2`$ and we end at $`A_J`$. Moreover

```math
F_{j+1}-F_j=(1-p_j)(A_{j+1}-A_j)+p_j/2
 +(p_{j+1}-p_j)(b-d_{j+1}).
```

The last term is $`O(p_j/k)`$, hence the increment lies in $`[0,1]`$. The rounded counts therefore give a schedule, assigning a point to the left exactly on an increase. For any parent where these tests fail use a feasible schedule, say by filling all required left slots first. By the uniform estimates, almost surely no such fallback occurs for all sufficiently large $`k`$.

At the midpoint of the parent the output discrepancy function is, up to $`p_j b+O(1)`$, a convex combination of the input discrepancy function there and the average of its values at the two endpoints, with weights $`1-p_j,p_j`$. At endpoints the functions agree. Within each child interpolate the output discrepancy linearly at cost $`o(k)`$ by the uniform estimate. Thus $`D_N(y)\le D_N(x)+o(k)`$ throughout the stage, proving the discrepancy assertion since $`\log N\asymp k`$.

## Removing the dependence in the correlation estimate

For each $`N_{k-1}<N\le N_k`$ compare the actual sample to an independent sample using the **same** lists. In every completed stage $`j`$ after initialization take exactly
$`\lfloor(N_j-N_{j-1})/2^j\rfloor`$ points per level $`j`$ cell, always from the start of the list. At stage $`k`$ use $`\lfloor(N-N_{k-1})/2^k\rfloor`$ in each cell. Ignore the initialization. All these prefix lengths are deterministic.

For each fixed $`A>0`$ the two samples differ in $`o(N/k^A)`$ labels almost surely. Indeed, the actual number added to any child in any stage $`j`$ up to any time differs from the equal-share real number by $`O(j)`$, by the discrepancy bound at both times applied to the two endpoints. The finitely many early exceptions cost a fixed random constant. Summing yields $`O(k2^k)+O(1)`$, as required.

In a circular interval of length $`O(1/N)`$ both samples together have at most $`O(k)`$ points almost surely, uniformly. For the actual sequence this follows from discrepancy. For the comparison sample it follows by bounding even the full candidate lists through stage $`k`$ on a grid with spacing $`1/N_k`$, using the same independent-indicator tail argument as above with bounded mean per grid cell and $`O(2^k L_k)`$ cells. Any such interval meets a bounded number of grid cells. Consequently each differing label affects only $`O_{r,B}(k^{r-1})`$ tuples in the box count, since every other point must lie within bounded distance divided by $`N`$ of it. The normalized difference tends to zero.

For the comparison sample let $`f_i`$ be the densities of the independent points, indexed by candidate labels. Uniformly almost everywhere,

```math
\sum_i f_i=N+o(N),\qquad \max_i f_i=o(N).
```

Indeed in each stage $`j`$ the stratum counts in the deterministic prefixes differ from the mean by at most one. Thus the density sum in that stage differs from the prescribed whole-stage or partial-stage size by $`O(2^j M_j)`$, also the individual density bound. Summing gives $`o(N)`$ since $`M_j/L_j\to0`$ and $`N_j`$ grows geometrically. The omitted initialization is fixed.

For any fixed $`h`$ the sum of products $`\prod_{a=1}^h f_{i_a}(t_a)`$ over distinct labels is therefore $`N^h(1+o(1))`$ uniformly almost everywhere. The unrestricted product of sums has this asymptotic and each equality of two labels costs at most $`o(N)O(N)^{h-1}`$. Integrating over the tuple event gives expected count $`N(|B|+o(1))`$. To bound its variance by $`O_{r,B}(N)`$, discard pairs of disjoint tuples by independence. For each overlap pattern on $`h`$ labels all positions lie within $`O_B(1/N)`$ of a shared point. Integrating the $`O(N^h)`$ density bound over this region costs $`O(N)`$.

By Chebyshev and Borel–Cantelli we obtain the claimed limits along $`N=m^2`$ simultaneously for all orders and rational boxes, then for the actual sequence by comparison. For $`m^2\le N\le(m+1)^2`$ sandwich the actual unnormalized count between those at the neighboring squares using slightly contracted and expanded rational boxes. These can be chosen arbitrarily close inside and outside $`B`$ since both scale ratios tend to one (use an empty lower box for a degenerate coordinate). This proves the full assertion, including arbitrary endpoint conventions.

## Stronger uniform statement

In fact one may replace $`\langle y_{i_a}-y_{i_1}\rangle`$ in the theorem by $`\langle y_{i_a}-y_{i_1}-z_a\rangle`$ and take the supremum of the absolute error over **all** vectors $`z\in\mathbb T^{r-1}`$. In particular the sequence has inhomogeneous PPC simultaneously at every shift, uniformly. The following moment argument is optional for Open Problem 6.1.

The comparison by differing labels still works uniformly. Once a label and its role in the tuple are fixed, each other point must lie in an interval of length $`O_B(1/N)`$, translated by a difference of shifts (set $`z_1=0`$). The comparison sample expectation estimate is also uniform because the volume of the event is unchanged.

For this independent sample let $`W`$ be the unnormalized tuple count at fixed $`z`$. We claim that for every positive integer $`q`$,

```math
\mathbb E(W-\mathbb EW)^{2q}=O_{q,r,B}(N^q)
```

uniformly in $`z`$. Expand into products of centered indicators. Group terms by the equality pattern of labels among the $`2q`$ tuples. Join tuples sharing a label. A singleton component gives zero by independence, so at most $`q`$ components survive. For a surviving pattern expand each centered factor as the indicator minus its mean and bound each resulting term separately. A mean can be represented by testing the tuple on fresh independent copies of its points with the same individual densities. Different mean factors use mutually independent copies. The graph still records all label equalities, including those involving these copies: the copies are independent variables, not fresh label choices.

For clarity, sum over assignments of distinct labels to pattern vertices, and integrate the points and copies. Each component costs $`O(N)`$. To see this, order its tuples starting at any one, with each subsequent tuple meeting an earlier one in some label. Introduce each label at its first occurrence, along with all independent variables for it, including any copies. Eliminate tuples in reverse order. For a noninitial tuple, a previously introduced label anchors it, with the appropriate point or copy already among the variables left fixed. Every newly introduced label must have its point used in the tuple within a prescribed translated interval of length $`O_B(1/N)`$ given the anchor. Its other copies have total mass one. Summing and integrating that label costs $`O(1)`$ by $`\sum f_i=O(N)`$, uniformly in the earlier variables. We may drop exclusions of repeated labels in these upper bounds on sums of nonnegative integrals. A tuple introducing no new labels costs at most one. For the initial tuple the anchor label itself costs $`O(N)`$ and every other label costs $`O(1)`$ as before. This proves the claimed bound by multiplying over components and summing the finitely many expansions and patterns.

Apply Markov's inequality at any fixed normalized tolerance on a shift grid of mesh $`N^{-2}`$ in every coordinate. The failure probability is $`O(N^{2(r-1)-q})`$, summable for $`q=2r`$. Borel–Cantelli for rational boxes and tolerances, followed by sandwiching with rational boxes having arbitrarily small inward and outward margins, proves the uniform claim. The replacement of shifts by grid shifts moves the scaled coordinates by at most $`1/N`$ near any fixed bounded box. No interpolation in the sample size is needed.

## Prior work and what is new

[Porath, Theorem 1.1](https://arxiv.org/pdf/2609.21689#page=3) and [Tan, Zhang and Zhou, Theorem 1.1](https://arxiv.org/pdf/2611.06041v2#page=2) already give low-discrepancy sequences with PPC. In particular [Porath's proof of Proposition 3.1](https://arxiv.org/pdf/2609.21689#page=7) bounds the unnormalized displacement error by $`o(\log N)`$ for her specific binary van der Corput input. [Lachman and Regavim, Theorems 1.2 and 1.5](https://arxiv.org/pdf/2109.05379#page=4) use random perturbations to obtain Poissonian correlations of all fixed orders under discrepancy and regularity assumptions. What is added here is a prefixwise upper comparison for **every** input of optimal discrepancy order, with all fixed orders of correlations uniformly in their shift vectors. This gives the equality in Open Problem 6.1 without computing the unrestricted constant. The proof is probabilistic and uses no numerical search.
