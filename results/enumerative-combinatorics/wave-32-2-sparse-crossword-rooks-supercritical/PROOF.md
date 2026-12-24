> **ID:** `Wave 32.2` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [arXiv:2609.03081 Q4.3](https://arxiv.org/abs/2609.03081)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/crossword_sparse_second_order.py`](checks/crossword_sparse_second_order.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Answers, on the logarithmic scale, the clause "n ≪ k ≪ n²" of Lewis–Won Question 4.3 (log M ~ k log(n²/k)), and extends A. C. Li's sparse estimates (Zenodo [10.5281/zenodo.22554171](https://doi.org/10.5281/zenodo.22554171), Sept 2026: relative sandwich e^{±Ck²/n} for k ≤ cn, the constant −27/50 and the limit for k/√n → λ < ∞) to a uniform second-order expansion for 1 ≤ k ≤ cn (−27/50 is Li's), a cubic coefficient 9279/61250 (computer-assisted triple count), a variational rate at small linear density, the first-order k = Θ(n) asymptotic and existence (not evaluation) of the dense rate.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-32-2.md)

---

# Mean crossword rook counts from dilute corrections to intermediate density

**Scope.** Complete intermediate-regime clause, on the logarithmic scale, and substantial sparse-regime refinements to Lewis–Won, [Question 4.3](https://arxiv.org/html/2609.03081#S4.SS3). Extends the sparse estimate of Alex Chengyu Li ([preprint, Zenodo](https://doi.org/10.5281/zenodo.22554171), §§2–4) beyond its bounded $`k/\sqrt n`$ window. The constant $`-27/50`$ and its bounded-window interpretation are due to Li; this draft proves uniform extension and error control, not a new value for that constant. The fixed positive black fraction has a variational rate in the last section, not an explicit evaluation.

## Source question and summary of what is proved

A *crossword grid* is an $`n\times n`$ array of black and white cells; a *word* is a maximal run of white cells in a row (across) or column (down); a *complete rook placement* is a set of white cells meeting every word exactly once. Write $`T(n,k)`$ for the number of pairs (grid with exactly $`k`$ black cells, complete placement on it) and $`M(n,k)=T(n,k)/\binom{n^2}{k}`$ for the mean number of placements of a uniformly random grid with $`k`$ black cells. Lewis and Won ([arXiv:2609.03081](https://arxiv.org/abs/2609.03081), §4.3, Question 4.3 and the paragraph after it) ask for the expected number of placements, note that $`M(n,k)\sim n!(n/36)^k`$ should hold for fixed $`k`$ and perhaps for $`k=o(\sqrt n)`$, and ask "What is the average number of rook placements in this regime [$`k=o(n)`$]? What can be said when $`n\ll k\ll n^2`$ or when $`k=\Theta(n^2)`$?" This file proves:

1. (Theorem below) for an absolute $`c>0`$ and uniformly in $`1\le k\le cn`$, $`\log\bigl(M(n,k)/(n!(n/36)^k)\bigr)=-\tfrac{27k^2}{50n}+O(k/n+k^2/n^{3/2}+k^3/n^2)`$, and the same for the number $`A(n,k)`$ of ASMs with $`k`$ entries $`-1`$ normalized by $`n!n^{3k}/(36^kk!)`$;
2. the third-order refinement with cubic coefficient $`9279/61250`$ (uses the computer count 13,140);
3. a variational formula for $`\lim n^{-1}\log\bigl(M(n,k)/(n!(n/36)^k)\bigr)`$ when $`k/n\to\lambda`$ with $`\lambda`$ in a small interval $`(0,c)`$;
4. $`\log M(n,k)\sim k\log(n^2/k)`$ whenever $`k/n\to\infty`$ and $`k/n^2\to0`$ (the source's clause $`n\ll k\ll n^2`$, on the logarithmic scale);
5. $`\log M(n,k)=(n+k)\log n+O(n)`$ uniformly for $`\lambda_-n\le k\le\lambda_+n`$;
6. for $`k/n^2\to\rho\in[0,1]`$, existence of $`\lim n^{-2}\log M(n,k)=s(\rho)-H(\rho)`$ with $`s`$ the concave majorant of finite-board data; $`s`$ is not evaluated.

## Theorem

Let $`M(n,k)`$ be the mean number of complete rook placements, with $`k`$ distinct black cells chosen uniformly from an $`n`$-by-$`n`$ grid. For some absolute $`c>0`$, uniformly for $`1\le k\le cn`$,

```math
\log\frac{M(n,k)}{n!(n/36)^k}
=-\frac{27 k^2}{50n}
+O\!\left(\frac{k}{n}+\frac{k^2}{n^{3/2}}+\frac{k^3}{n^2}\right).
```

In particular, $`M(n,k)\sim n!(n/36)^k e^{-27k^2/(50n)}`$ if $`k=o(n^{2/3})`$. If $`\sqrt n\ll k\ll n`$, the logarithm of the normalized mean is $`-(27/50+o(1))k^2/n`$. The unnormalized count of grid-placement pairs and the number of ASMs with $`k`$ negative entries obey the same expansion after normalization by $`n!n^{3k}/(36^k k!)`$.

## Components and their activities

A grid-placement pair gives a signed bipartite graph: vertices are rows and columns; black cells are negative edges and rook cells positive. In each row with $`d`$ negative cells, the number of positives is $`d+1`$ minus the number of empty prospective white runs (two ends and the $`d-1`$ spaces between consecutive negatives). The same holds for columns. Since $`k<n`$, all rows and columns have at least one white word and at least one positive. A component with no negative is thus a single positive edge. Delete those components temporarily.

For a component with $`h\ge1`$ negatives, $`p`$ positives, $`u`$ rows and $`v`$ columns, put $`\delta_r=u+h-p,\ \delta_c=v+h-p,\ \delta=\delta_r+\delta_c`$. These are nonnegative, and $`u,v\le 2h+1`$: connectedness gives $`p+h\ge u+v-1`$ and substitute either identity for $`p`$. Put $`\ell=p+h-(u+v)+1`$, the cycle rank, and $`D=3h-(u+v)/2`$. Then

```math
D=h-1+\ell+\delta/2.
```

When $`\delta=0`$ the component, compressed to its used row and column coordinates, is a square ASM. Embedding it on any equally sized row and column subsets preserves the signed word property. An irregular component need not embed on arbitrary subsets; dropping those restrictions gives an upper bound.

For fixed parameter values $`h,u,v,\ell`$, the coefficient for ordering component vertices is its number of possible signed graphs on the ordered row and column sets divided by $`u!v!`$. It is bounded by

```math
C^h\frac{(Ch^2)^\ell}{\ell!}.
```

Indeed use any spanning tree on $`q=u+v`$ named vertices, at most $`q^{q-2}`$ choices allowing nonbipartite trees as an upper bound; choose $`\ell`$ additional edges from at most $`uv=O(h^2)`$; choose signs freely for $`O(h)`$ edges. The ratio $`q^{q-2}/(u!v!)\le (2e)^q`$ follows from $`u!v!\ge q!/2^q`$. Polynomially many possible $`u,v`$ or ancillary parameters per $`h`$ can be absorbed in $`C^h`$.

## The two component weights needed exactly

For $`h=1,\delta=0`$ there is one component, the elementary cross, with $`u=v=3`$; activity $`w_1=1/36`$. More generally if $`h=1`$ there is just one black row and one black column, all other vertices of degree one, so $`\ell=0`$. A deficit in either axis forces that black cell to be on the corresponding outer boundary of the full grid.

For $`h=2,D=1`$ we must have $`\ell=\delta=0`$ and $`u=v=5`$. The number of ordered components is 44 (Li, Lemma 4.1); here is the short check. When the negatives share a row, their columns occupy the second and fourth ranks on five columns. The shared row is the middle of the five rows; assign the two rows on each side to the two negative columns in $`2!^2=4`$ ways. The transpose contributes 4. With distinct black rows and columns, all other vertices are leaves and the tree has exactly one positive bridge between the two core edges. Name the first negative by the bridge row. In the column order, its negative column lies between the bridge column (the second negative's column) and an ordinary column, while the bridge column itself lies between the other two ordinary columns. There are three orders with bridge column to the left of the first negative's column, and three reflected orders. The row-side constraints also give six orders, so this case contributes 36. Thus $`w_2=44/(5!)^2`$ and $`\gamma=w_2/w_1^2=99/25`$.

## Uniform upper bound relative to the all-cross count

Normalize by the exact all-cross count

```math
T_0=n!(n)_{3k}w_1^k/k!,\qquad (n)_j=n(n-1)\cdots(n-j+1).
```

A list of components is assembled by allocating sorted disjoint row and column sets with denominators $`u!v!`$, dividing by multiplicity factorials, and inserting a permutation on the unused rows and columns. For an actual configuration the total row and column counts in the core coincide, say $`S`$. Its common factorial multiplier is $`n!(n)_S`$. Here $`S=3k-\sum D`$. Bound the ratio $`(n)_S/(n)_{3k}`$ by $`N^{-\sum D}`$, where $`N=n-3k\ge n/2`$. With this inequality in place one may sum even over lists with unequal totals, viewing the same nonnegative component factors as an upper bound (they need not describe actual configurations).

Retain a further restriction for irregular single-negative components. Their deficit $`\delta`$ is the number (one or two) of boundary demands. For any fixed component list and assignment of which endpoint (left or right, top or bottom) hosts each demand, the fraction of allocations that can realize those demands is at most $`(C/n)^{\sum\delta}`$ over these components. To see it, the two axis allocations are independent and uniform partitions of chosen coordinate sets into labeled groups of specified sizes (possibly generated by a uniformly random permutation of all coordinate labels). Each demanded global label must belong to a group of size at most three. On each axis repeated demands for the same global label in different groups are impossible; otherwise impose at most two demands, and their probability is at most $`3^a/(n)_a`$ for $`a\le2`$. Choices of endpoints cost at most $`2^{\sum\delta}`$, already absorbed in $`C`$. Ignoring all other embedding restrictions leaves a valid upper bound. This extra boundary suppression is necessary to distinguish the quadratic term; merely allowing arbitrary half-cross interleavings can overcount at that scale.

In the normalized assembly, a noncross component with $`h`$ negatives and ordered coefficient $`w`$ has activity $`w w_1^{-h}N^{-D}`$, with the boundary correction just proved for irregular singles. Inserting a list with $`H`$ negatives uses $`(k)_H`$ relative to the all-cross count. Upper-bound it by $`k^H`$, then sum with the multiplicity denominators to get the exponential of the sum of activities evaluated at black-cell variable $`k`$. The terms of this exponent are:

- $`h=2,D=1:\ \gamma k^2/N=\gamma k^2/n+O(k^3/n^2)`$.
- $`h=1`$ irregular: $`O(k/n^{3/2})`$ by $`D=\delta/2`$ and the extra boundary suppression.
- $`h=2,D>1:\ O(k^2/n^{3/2})`$.
- $`h\ge3:\ O(k^3/n^2)`$ in total. For one $`h`$, the spanning-tree bound and $`D=h-1+\ell+\delta/2`$ give at most $`C^h k^h N^{1-h}\exp(Ch^2/N)`$ after summing $`\ell`$. Since $`h\le k\le cn`$ the extra exponential can be absorbed into a new $`C^h`$, and the sum over $`h\ge3`$ is geometric for a sufficiently small absolute $`c`$.

Consequently $`\log(T/T_0)\le\gamma k^2/n+O(k/n^{3/2}+k^2/n^{3/2}+k^3/n^2)`$.

## Matching lower bound without the bounded-window assumption

Use only clean crosses and maximal two-negative components. For $`j`$ doubles and $`k-2j`$ singles the ratio to $`T_0`$ is

```math
\frac{(k)_{2j}}{j!}\gamma^j
\frac{(n)_{3k-j}}{(n)_{3k}}
\ \ge\ \frac{(k)_{2j}}{j!}(\gamma/n)^j.
```

The lower-bound sum is the matching partition function $`Z_k`$ of the complete graph on $`k`$ labeled vertices with weight $`w=2\gamma/n`$ per edge. There is no requirement that the typical number of doubles stay bounded. The recurrence $`Z_i=Z_{i-1}+(i-1)w Z_{i-2}`$, $`Z_0=Z_1=1`$, yields $`Z_i/Z_{i-1}=1+(i-1)w+O(i^2w^2)`$, since the preceding ratio lies in $`[1,1+(i-2)w]`$. Summing logarithms gives $`\log Z_k=\gamma k(k-1)/n+O(k^3/n^2)`$. The lower bound consists entirely of ASMs, so applies to both counts. Inserting

```math
\log((n)_{3k}/n^{3k})=-9k^2/(2n)+O(k/n+k^3/n^2),\qquad
\log(n^{2k}/(n^2)_k)=O(k^2/n^2)
```

proves the theorem.

## Prior work and what is new

*Credits (verification campaign).* A. C. Li, "Uniform Sparse Asymptotics for Crossword Rook Placements", Zenodo [10.5281/zenodo.22554171](https://doi.org/10.5281/zenodo.22554171) (v1, created 6 Sept 2026): Theorem 1.1 ($`e^{-Ck^2/n}\le A/D,\ T/D\le e^{Ck^2/n}`$ for $`1\le k\le cn`$, and $`M\sim n!(n/36)^k`$ for $`k=o(\sqrt n)`$), Theorem 1.2 (limit $`e^{-27\lambda^2/50}`$ for $`k/\sqrt n\to\lambda<\infty`$), Lemma 4.1 ($`a_{5,2}=44`$), the marked row–column component decomposition, and Proposition 5.4 (existence probability at fixed density). Lewis–Won [arXiv:2609.03081](https://arxiv.org/abs/2609.03081), Proposition 3.1: ASMs with $`-1`$s at the black cells are exactly the complete placements on sparse grids with no boundary black cell; this is what makes every lower-bound configuration below (crosses, doubles, triples, diamonds) a valid grid-placement pair. The fixed-$`k`$ asymptotic $`A(n,k)\sim n!n^{3k}/(36^kk!)`$ via contracted ASMs is due to Cori, Duchon and Le Gac (ALEA 2010 slides, cited by Li as Le Gac 2011; not opened by the campaign). *What this writeup adds:* the exact coefficient of $`k^2/n`$ with a uniform remainder for all $`1\le k\le cn`$ (Li has only $`\Theta(k^2/n)`$ there), the cubic coefficient, the small-linear-density rate, the $`n\ll k\ll n^2`$ and $`k=\Theta(n)`$ asymptotics and the dense-rate existence statement; none of these is in Li's note or in the source.

*Original paragraph.* Li proves the $`e^{O(k^2/n)}`$ relative sandwich, the $`k=o(\sqrt n)`$ equivalent, and the limit with coefficient $`-27/50`$ for $`k/\sqrt n\to\lambda<\infty`$, using component decomposition and the same two leading weights. The exact coefficient with a uniform remainder for unbounded $`k/\sqrt n`$ is not in that preprint (checked §§1, 3–4). The distinct arguments above are normalization by the true all-cross count, keeping the boundary penalty for *every* irregular single in the upper bound, and estimating the full lower assembly by a matching partition recurrence. Related initial-fixed-$`k`$ ASM counting and component tools are not new here. Other crossword result claimants (IsItSolved, trureturing, Davis, OpenVersions) address different questions or restricted configurations in the searches located. Priority is not certified.

## Third-order extension and the $`n^{2/3}`$ scaling limit

The uniform expansion can be sharpened to

```math
\log\frac{M(n,k)}{n!(n/36)^k}
=-\frac{27 k^2}{50n}+\frac{9279 k^3}{61250 n^2}
+O\!\left(\frac{k}{n}+\frac{k^2}{n^{3/2}}+\frac{k^4}{n^3}\right)
\quad(1\le k\le cn).
```

In particular the equivalent retaining both exponential terms holds for $`k=o(n^{3/4})`$. When $`k/n^{2/3}\to\lambda<\infty`$, the mean divided by $`n!(n/36)^k e^{-27k^2/(50n)}`$ tends to $`e^{(9279/61250)\lambda^3}`$. This also holds for the ASM count with normalization $`n!n^{3k}/(36^k k!)`$.

**Triple activity.** For $`h=3,D=2`$ one has $`\ell=\delta=0`$ and $`u=v=7`$. The ordered count is 13,140, computed by the finite, exact replay in [`checks/crossword_sparse_second_order.py`](checks/crossword_sparse_second_order.py) in two ways. The first enumerates alternating row vectors with partial column sums in $`\{0,1\}`$ and final column sums one. The second runs backward through interlacing subsets for each row's cumulative column sums; a deletion between consecutive subsets counts one minus. The two enumerators independently filter for three minuses and connected support. These are exhaustive finite sums defining the constant, with no numerical cutoff in the theorem. Thus the normalized triple activity is

```math
\eta=\frac{13140\cdot36^3}{(7!)^2}=\frac{5913}{245}.
```

**Assembly estimate.** Keep as principal types the clean cross, double, and maximal triple. Set $`N=n-3k`$ as before, and use the matching partition function $`Z_i`$ on $`i`$ labeled indices with complete edge and triple sets, weights $`a=2\gamma/N`$ and $`b=6\eta/N^2`$ respectively. The normalized principal-type count, before replacing the true factorial multiplier, has term
$`(k)_{2j+3r}\gamma^j\eta^r/(j!r!)`$ times $`(n)_{3k-j-2r}/(n)_{3k}`$. Thus the upper normalized count of the principal contribution is $`Z_k`$.

The remaining components cost only a multiplicative factor

```math
\exp O(k/n^{3/2}+k^2/n^{3/2}+k^3/n^{5/2}+k^4/n^3)
```

for the full upper bound. To justify retaining $`Z_k`$, if a nonprincipal list uses $`J`$ negatives and the principal double/triple list uses $`H`$, bound $`(k)_{J+H}\le k^J (k)_H`$, not by $`k^{J+H}`$. Then sum the nonprincipal lists with their multiplicity factorials. Their individual bounds follow as before: deficit one boundary demand for an irregular single, at least $`3/2`$ for other doubles, at least $`5/2`$ for other triples, and the geometric sum starting at four negatives. This controls the irregular contribution without needing its detailed enumeration.

For a lower bound include just the principal types; for their assembly deficit $`D=j+2r`$, the ratio of the actual factorial multiplier to the one used in $`Z_k`$ is

```math
\prod_{t=1}^D(1+t/N)^{-1}
\ \ge\ \exp[-D(D+1)/(2N)].
```

Use the probability law on principal assemblies proportional to the terms in $`Z_k`$. Differentiating the partition sum or marking selected hyperedges gives

```math
\mathbb E[j]\le\gamma k^2/N,\quad
\mathbb E[r]\le\eta k^3/N^2,\quad
\mathbb E[(j)_2]\le(\gamma k^2/N)^2,\quad
\mathbb E[(r)_2]\le(\eta k^3/N^2)^2,\quad
\mathbb E[jr]\le(\gamma k^2/N)(\eta k^3/N^2).
```

For example, the first double mark gives exactly $`(k)_2(\gamma/N)Z_{k-2}/Z_k`$, and the other marks are analogous, with suitable falling-factorials. The residual partition function is no larger than $`Z_k`$, since weights are nonnegative and adding unused labeled vertices preserves all old packings. Therefore $`\mathbb E[D(D+1)]/N=O(k^2/n^2+k^4/n^3)`$; Jensen's inequality gives this same logarithmic error in the lower bound. Combining shows that $`\log(T/T_0)`$ differs from $`\log Z_k`$ by at most $`O(k^2/n^{3/2}+k^4/n^3)`$, since $`k\ge1,\ k\le cn`$.

**Free energy of the principal assemblies.** Let $`R_i=Z_i/Z_{i-1}`$, $`R_1=1`$. With $`A_i=(i-1)a`$, $`B_i=\binom{i-1}{2}b`$, conditioning on the hyperedge containing the last index gives

```math
R_i=1+A_i/R_{i-1}+B_i/(R_{i-1}R_{i-2}),
```

omitting terms with zero coefficient. For $`i\le k\le cn`$, it follows directly that $`R_i=1+O(i/n)`$, then $`R_i=1+A_i+O(i^2/n^2)`$, and a third substitution gives

```math
\log R_i=A_i+B_i-A_i A_{i-1}-A_i^2/2+O(i^3/n^3).
```

Summing yields

```math
\log Z_k=\frac{\gamma k(k-1)}N+\frac{\eta(k)_3-2\gamma^2k^3}{N^2}
+O(k^2/n^2+k^4/n^3).
```

Since $`N=n-3k`$, its cubic coefficient in powers of $`1/n`$ is $`3\gamma+\eta-2\gamma^2`$. The baseline $`\log((n)_{3k}/n^{3k})`$ subtracts $`9/2`$ at both quadratic and cubic orders. The denominator for choosing the black cells has logarithmic error $`O(k^2/n^2)`$, yielding cubic coefficient $`3\gamma+\eta-2\gamma^2-9/2=9279/61250`$ and the displayed theorem. No dense-grid conclusion is claimed.

## Logarithmic growth at small positive linear defect densities

There is also a limiting normalized rate for $`\frac{k}{n}\to\lambda`$ with $`\lambda`$ in some absolute interval $`0<\lambda<c`$. It is given by the ordered **tree components** in the preceding assembly, with no truncation approximation. For every $`h\ge1`$ define $`a_h`$ to be the finite number of connected $`(2h+1)`$-by-$`(2h+1)`$ ASMs with $`h`$ negatives, and put

```math
c_h=\frac{36^h a_h}{((2h+1)!)^2},\qquad C(z)=\sum_{h\ge1} c_h z^h.
```

The graph of such an ASM is a tree, because $`D=h-1`$. The previous spanning-tree bound implies $`c_h\le C_0^h`$ for an absolute $`C_0`$, so the series converges for sufficiently small $`z`$. In particular $`c_1=1,c_2=99/25,c_3=5913/245`$.

For small positive $`\lambda`$, let $`z>0`$ be the unique small solution and put $`u,\nu`$ as follows:

```math
\frac{zC'(z)}{1+C(z)}=\frac{\lambda}{1-2\lambda},
\qquad
u=\frac{1-2\lambda}{1+C(z)},\qquad \nu=uC(z).
```

The left side is the mean of the distribution on nonnegative integers with mass proportional to $`1,c_1z,c_2z^2,\ldots`$. Its derivative with respect to $`\log z`$ is the variance, which is positive. It starts at zero with derivative 1 with respect to $`z`$, so the required solution exists and is unique in the convergence interval for small $`\lambda`$.
Then

```math
\lim_{n\to\infty}\frac1n
\log\frac{M(n,k)}{n!(n/36)^k}
=\lambda\log\frac{\lambda}{z}-3\lambda-(1-2\lambda)\log u.
```

The same normalized rate holds for the number of ASMs with $`k`$ negatives. This is a logarithmic equivalent, not a sharp multiplicative equivalent at positive linear density.

### Why only tree components contribute to the exponential rate

Consider a component list with a tree part containing $`k-J`$ negatives and a nonprincipal part with $`J`$. Here nonprincipal means any component with $`\ell+\delta/2>0`$, i.e. beyond the minimum deficit $`h-1`$; the principal class now includes **all** square tree components. Replace the nonprincipal list temporarily by $`J`$ elementary crosses, leaving the tree part unchanged. Its core size $`S'`$ then satisfies $`S'\le3k`$; the actual core size is smaller by exactly the total deficit $`D_{\mathrm{bad}}`$ of the deleted components. Thus the original factorial multiplier over the replacement one is at most $`N^{-D_{\mathrm{bad}}}`$, $`N=n-3k`$. The multiplicity factorial for crosses changes by at most $`k^J`$; the activity denominator is $`w_1^J`$, as previously. Sum over the nonprincipal lists ignoring placement restrictions, independently of the principal lists (each replacement list can be used as an upper bound even if removal of its crosses cannot recover the input). This gives a multiplicative upper bound on the tree count of the exponential of the sum of nonprincipal activities at $`k`$. For $`h=1`$ its contribution is $`O(k/\sqrt n)`$ even ignoring endpoint suppression. For $`h\ge2`$ it is at most $`C^h k^h N^{1-h}/\sqrt N`$ for each $`h`$: terms with $`\delta>0`$ gain $`N^{-1/2}`$, and those with $`\ell\ge1,\delta=0`$ gain $`O(h^2/N)`$ via the spanning-tree bound and $`e^x-1\le xe^x`$; absorb polynomial factors into $`C^h`$. For small enough fixed $`c`$, the sum is $`O(\sqrt n)`$, hence has no effect after division of the logarithm by $`n`$. All square tree lists yield actual ASMs on arbitrary allocated coordinates, so the exact tree count is a lower bound.

### Exact tree count and tilt

A tree component with $`h`$ negatives uses $`2h+1`$ rows and columns. For a list of multiplicities $`m_h`$ with $`\sum h m_h=k`$ and $`J=\sum m_h`$, the common core size is $`2k+J`$. Therefore the tree count relative to $`n!n^{3k}/(36^k k!)`$ is

```math
\frac{k!}{n^k}\sum_{\sum h m_h=k}
\frac{(n)_{2k+J}}{n^{2k+J}}
\prod_{h\ge1}\frac{(nc_h)^{m_h}}{m_h!}.
```

All lists fit because $`3k<n`$. For $`\lambda_n=k/n`$ choose $`z,u,\nu`$ as in the theorem at $`\lambda_n`$, and independent Poisson $`Y_h`$ with means $`n u c_h z^h`$. Put $`K=\sum hY_h,\ J=\sum Y_h`$. Then $`\mathbb E K=k`$, $`\mathbb E J=n\nu`$, both variances are $`O(n)`$, and the last sum equals

```math
e^{n\nu}z^{-k}\;\mathbb E\!\left[\mathbf 1_{\{K=k\}}\frac{(n)_{2k+J}}{n^{2k+J}}u^{-J}\right].
```

The logarithm of the factor inside the expectation divided by $`n`$, on $`K=k`$, is $`f(2\lambda_n+J/n)-(J/n)\log u+o(1)`$, uniformly, with $`f(s)=\int_0^s\log(1-t)\,dt=-s-(1-s)\log(1-s)`$. The strictly concave expression is maximized at $`J/n=\nu`$, since $`2\lambda_n+\nu=1-u`$. This gives the upper rate. For the lower, with probability tending to one the contributions of $`h\ge2`$ to each of $`K,J`$ are within $`n^{2/3}`$ of their means. Conditional on such a choice, $`Y_1`$ is independent and can supply the exact $`K=k`$, at distance $`O(n^{2/3})`$ from a positive linear mean. By Stirling its probability there is $`\exp(-o(n))`$, and then $`J/n=\nu+o(1)`$. This yields the same rate. Stirling for $`k!/n^k`$ contributes $`\lambda\log\lambda-\lambda`$; choosing black cells without replacement versus $`n^{2k}/k!`$ changes the logarithm by $`O(k^2/n^2)=O(1)`$. The resulting expression is
$`\lambda\log(\lambda/z)-\lambda+\nu+f(2\lambda+\nu)-\nu\log u =\lambda\log(\lambda/z)-3\lambda-(1-2\lambda)\log u`$, as asserted.

## The full intermediate sparsity regime $`n\ll k\ll n^2`$

This answers a different explicitly asked part of [Lewis–Won Question 4.3](https://arxiv.org/html/2609.03081#S4.SS3):

```math
\boxed{\quad \log M(n,k)\sim k\log(n^2/k)\qquad
\text{if } k/n\longrightarrow\infty,\quad k/n^2\longrightarrow0.\quad}
```

This is a logarithmic asymptotic for the unconditional mean, not a typical-grid claim. A lower bound must count many black sets, not just exhibit a grid with many placements. The following construction gives the required entropy from **both** the black sets and their rook placements. Neither this regime nor the bound is in Li's paper (which gives sparse means, and an existence-probability upper bound at fixed positive density).

### Upper bound

If a grid has $`w`$ nonempty across words, then $`w\le n+k`$ and their lengths sum to $`n^2-k`$. Ignoring down-word constraints, the number of placements is at most $`((n^2-k)/w)^w`$ by arithmetic–geometric mean. The function $`x\log(n^2/x)`$ increases through $`x=n^2/e`$, and $`n+k=o(n^2)`$. Thus every grid, and hence the mean, has logarithm at most $`(n+k)\log(n^2/(n+k))\sim k\log(n^2/k)`$.

### Lower bound: two sources of factorial choices

On a square of side $`m=2t+1`$, use the standard diamond ASM: with the center indexed by 0, the entry at $`(i,j)`$ is zero for $`|i|+|j|>t`$, and is $`(-1)^{t-|i|-|j|}`$ otherwise. Every row and column alternates starting and ending at $`+1`$. There are $`a=t^2`$ negative cells, all interior and no two edge-adjacent. Treat the negatives as black macro cells, and the positives as one fixed complete macro rook placement, of size $`m+a`$.

Replace every macro cell by an $`s`$-by-$`s`$ block. Replace a black cell by an independently chosen permutation matrix of $`s`$ **black** cells (one per fine row and fine column in the block, rest white). Replace a white cell by an all-white block. This provides exactly $`(s!)^a`$ distinct fine black sets. Every macro across word has $`s`$ fine copies, one in each fine row through its macro row, and likewise for down words. This is because a black block has one black per fine row or column, so the two neighboring fine words extend right up to that black square. Each intervening macro word is nonempty since macro blacks are non-adjacent, and both end words exist since there is no macro boundary black. In particular there are no extra fine words confined within a black block. Each selected white macro rook block can now be filled with any of its $`s!`$ ordinary permutation rook arrangements: all its fine across and down words are met exactly once, and no other chosen block meets any of those macro word copies. Hence there are at least $`(s!)^{m+a}`$ placements for each black set.

### Exact orders and exact black counts

For any integer $`r\ge1`$ a diagonal sum of diamond ASMs and, if necessary, an identity padding realizes $`r`$ negatives whenever the available side length is at least $`16\sqrt r`$. Indeed remove the largest square $`u^2\le r`$, giving one diamond of size $`2u+1`$ and remainder at most $`2u`$, then recurse. For $`r<16`$ use $`r`$ copies of the size-three diamond, of total side $`3r\le16\sqrt r`$. For $`r\ge16`$ the inductive bound is $`(2\sqrt r+1)+16\sqrt{2\sqrt r}\le 16\sqrt r`$. The empty negative count is realized by an identity. Negative cells are always interior to the whole block and the signed support determines a complete placement.

Take $`q=\lceil C(\sqrt n+k/n)\rceil`$ with a sufficiently large absolute constant $`C`$; here $`q=o(n)`$. Let $`t=\lfloor2k/n\rfloor`$, $`m=2t+1`$, and $`s=\lfloor(n-q)/m\rfloor`$. Eventually $`t,s\to\infty`$, $`s\sim n^2/(4k)`$, and $`ms\le n-q`$. The main block uses $`k_0=t^2s\le k`$ blacks. From $`t^2/(2t+1)=t/2-t/[2(2t+1)]`$, its remainder satisfies

```math
0\le r=k-k_0\le n+kq/n+4(k/n)^2 .
```

This is $`o(k)`$, and $`16\sqrt r\le q`$ by taking $`C`$ sufficiently large. Put a fixed auxiliary ASM board with $`r`$ black cells on the remaining diagonal square of side $`n-ms`$, and keep every off-diagonal cell white. Both component boards have no black boundary cells. Consequently each of their end words merely extends into the adjoining all-white region, without creating any additional word; any union of placements on the two diagonal boards covers every word of the full board. This preserves all $`(s!)^a`$ black choices and all $`(s!)^{m+a}`$ rook choices. Their product in particular is at least $`(s!)^{2a}`$, with logarithm $`2k_0\log s-O(k_0)=(2+o(1))k\log(n^2/k)`$.

Finally $`\log\binom{n^2}{k}\sim k\log(n^2/k)`$ because $`k=o(n^2)`$. Divide the lower bound on grid-placement pairs by this denominator and combine with the upper bound. This completes the stated intermediate log asymptotic for every sequence in the full regime, with neither a divisibility nor a symmetry assumption. A fixed positive black fraction $`k/n^2\to\rho\in(0,1)`$ requires different estimates and is not settled by these arguments.

## Fixed positive black fraction: existence of a rate, not its evaluation

For completeness the remaining dense regime admits a general entropy statement. There is a concave continuous function $`s:[0,1]\to[0,\log 3]`$, with $`s(0)=s(1)=0`$, such that for *every* sequence $`k/n^2\to\rho`$,

```math
\frac1{n^2}\log T(n,k)\longrightarrow s(\rho),\qquad
\frac1{n^2}\log M(n,k)\longrightarrow s(\rho)-H(\rho)
```

where $`T=\binom{n^2}{k}M`$, and $`H(\rho)=-\rho\log\rho-(1-\rho)\log(1-\rho)`$. The function $`s`$ is the smallest continuous concave majorant (including the two endpoint values zero) of the finite-board data

```math
\left(\frac{j+2m+1}{(m+1)^2},\frac{\log T(m,j)}{(m+1)^2}\right)
\qquad(m\ge1,\ T(m,j)>0).
```

This gives a variational characterization via finite-board enumeration, not a closed-form dense exponent.

Here are the exact-count gluing details. Separate square tiles of side $`m`$ by a single black row and column, leaving any unused outer area black. Each placement extends independently, because separators are black. At a positive limiting fraction strictly between the all-white-tile density $`\rho_{\min}=(2m+1)/(m+1)^2`$ and 1, use any finite mixture of tile types, weighted by counts $`T(m,j)`$. Approximate the prescribed proportions by integers. To hit a prescribed exact global black count, adjust the mixture to first round **above** the target: replacing one tile by the all-black tile increases its count by at most $`m^2`$; replacing it by all-white lowers by at most $`m^2`$, and the all-black/all-white tiles together cover the full interval of approximate densities. Reserve an all-black square of side $`16m`$ at a corner (plus at least one black separator), losing only $`O_m(1)`$ tiles. Up to $`m^2`$ whites can be introduced into that square while preserving complete placements: decompose the desired white count $`d`$ as a sum of squares greedily, put the all-white squares along its diagonal and keep all off-diagonal cells black. For $`d<16`$ use $`d`$ singleton squares, and for $`d\ge16`$ the same induction as in the ASM filler gives side at most $`16\sqrt d`$. All white-square words are separated, and each square has a complete placement. Thus any residual gap after crossing the target in one tile replacement is correctable exactly. Outer area and the reserve, for fixed $`m`$, affect density by $`o(1)`$ as $`n\to\infty`$.

One convenient formal argument for the limit uses an upper envelope $`s^+(\rho)`$, the supremum of subsequential normalized limsups over all sequences with density tending to $`\rho`$. For any interior $`\rho`$, take a sequence of seed boards $`(m,j)`$ approaching this limsup. Their padded densities approach $`\rho`$. For any target sequence with density $`\rho`$, and any one sufficiently large fixed seed, use that seed on a $`1-o_m(1)`$ fraction of tiles, mixing with all-black or all-white tiles as needed. The correction fraction is at most $`|\rho-\rho_{\text{seed}}|/\min(\rho-\rho_{\min},1-\rho)+o_n(1)`$; the reserve corrects the integer gap. Hence the liminf along *every* target sequence is at least $`s^+(\rho)`$, by taking the seeds arbitrarily large. This also ensures positivity of $`T`$ eventually on every interior sequence. At densities tending to the endpoints the upper bounds just used (or, near 1, $`T\le\binom{n^2}{k}2^{n^2-k}`$) give rate at most zero. Eventual existence at the endpoints follows by the same tile argument with a seed size allowed to vary, or more directly: for $`k=o(n^2)`$, fill a square of side $`16\sqrt{k}=o(n)`$ by the ASM filler and pad with identity; for $`n^2-k=o(n^2)`$, use the white-square filler. This gives rate zero there.

Concavity follows by using two kinds of seed at the **same** large side $`m`$ with densities close to the chosen endpoints of a convex combination (the convergence for all sequences has already been established). Tile in the desired proportions, adjusting by $`o_m(1)`$ all-white or all-black tiles for the exact desired density when it is interior. It follows that $`s`$ majorizes each padded data point by taking identical tiles, and is continuous also at endpoints by the bounds. Conversely any continuous majorant of the padded data is at least $`s`$, by restricting its inequality to a sequence of seeds tending to any given density. Stirling for $`\binom{n^2}{k}`$ gives the mean rate. Evaluating this envelope explicitly as a function of positive $`\rho`$ is not done here.

## The transition $`k=\Theta(n)`$ at first order

For any fixed $`0<\lambda_-\le\lambda_+<\infty`$, uniformly for $`\lambda_- n\le k\le\lambda_+ n`$,

```math
\log M(n,k)=(n+k)\log n+O_{\lambda_-,\lambda_+}(n).
```

The word-length upper bound used for the intermediate regime proves the upper inequality. For the lower, choose a fixed diamond of size $`m=2t+1`$ whose number $`a=t^2`$ of negatives satisfies $`a/m>2\lambda_+`$. Put $`s=\lfloor k/a\rfloor`$, so $`ms<n/2`$, and inflate by $`s`$ as in the intermediate-regime construction. At most $`a-1`$ remaining blacks fit in a reserved diagonal block of constant side (depending only on $`a`$), via the exact ASM filler. Use a third, all-white diagonal block of side $`v=n-ms-O(1)`$, and let it have any ordinary permutation of rooks. Off-diagonal cells are white; no new words appear by the same gluing argument. Thus
$`\log T\ge(m+2a)\log(s!)+\log(v!)=(n+2k)\log n+O_{\lambda_-,\lambda_+}(n)`$
because $`s,v=\Theta(n)`$. The binomial denominator has logarithm $`k\log n+O_{\lambda_-,\lambda_+}(n)`$, giving the result. Determining the order-$`n`$ correction for arbitrary positive $`k/n`$, outside the small-linear analysis above, is not asserted.

## Reproducibility

Role of the computation: **MIXED**. The count 13,140 of connected $`7\times7`$ ASMs with three entries $`-1`$ is **THEOREM-CRITICAL** for the third-order extension (it fixes $`\eta=5913/245`$ and the cubic coefficient $`9279/61250`$). The main Theorem uses only $`a_{5,2}=44`$, which is also proved by hand above (and is Li's Lemma 4.1). The other blocks of the script are **SANITY-ONLY**: the crossword/ASM identity $`\sum_{\text{sparse interior }B}|\mathrm{RP}(G_B)|=A(n,h)`$ for $`2\le n\le 6`$, $`h\le2`$; a sympy series check that the small-linear-density rate expands as $`-\tfrac{27}{50}x^2+\tfrac{9279}{61250}x^3`$, consistent with the sparse expansion; and a final block ("skew-merged obstruction template counts") that does not concern this entry.

```
cd results/enumerative-combinatorics/wave-32-2-sparse-crossword-rooks-supercritical
python3 checks/crossword_sparse_second_order.py
```

Dependencies: Python ≥ 3.10 (`int.bit_count`), `sympy`. Runtime about 7 s. Expected output (all assertions pass, exit 0):

```
Connected clean counts: 1 44 pair activity: 99/25
Independent 7x7 connected triple counts: [13140, 13140] triple activity: 5913/245 cubic coefficient: 9279/61250
Verified crossword/ASM aggregate identity: 1187 grids
Independent series expansion of the linear-density rate: 9279*x**3/61250 - 27*x**2/50
Extreme-minimal skew-merged obstruction template counts: [5, 17, 5, 16, 5, 16, 28, 34]
```

The two enumerators of the theorem-critical count are exhaustive and exact: `asms(7,3)` generates every $`7\times7`$ matrix whose rows alternate $`+1,-1,\dots,+1`$ with partial column sums in $`\{0,1\}`$ and final column sums $`1`$ (that is, every ASM) with exactly three $`-1`$s; `triangles(7,3)` generates the same set independently from monotone-triangle (interlacing) data; `connected` tests connectivity of the row–column support graph.
