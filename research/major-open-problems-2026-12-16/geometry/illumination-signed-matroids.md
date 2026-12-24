# Antipodal illumination of signed matroid independence polytopes

For a loopless finite matroid $M$ on $E=[n]$, $n\ge1$, let
$$
 K(M)=\operatorname{conv}\{x:\operatorname{supp}x=B
                 \text{ a basis of }M,\ x_i=\pm1\ (i\in B)\}.
$$
Equivalently this is the unconditional hull of the independence polytope.

**Theorem.** $K(M)$ can be illuminated by at most $2^{n-1}$ pairs of opposite directions. Unless $M$ is a direct sum of rank-one matroids on one or two elements each, at most $2^{n-1}-1$ such pairs suffice. In the exceptional cases $K(M)$ is a parallelotope and its illumination number is $2^n$.

This proves both the Hadwiger–Boltyanski illumination bound, with its strictness clause, and the stronger bound of $2^{n-1}$ X-ray directions for the signed matroid class (compare the general $3\cdot2^{n-2}$ conjecture of Bezdek and Zamfirescu, as described in [Bezdek’s survey](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7F27C41CFFD601D04483DD758B4479C1/S0008439500014855a.pdf#page=1)). A direction pair gives one X-ray direction: the line through any point illuminated from one side meets the interior. No field representability is assumed.

## 1. Rank tests and parallel reduction

Write $r(F)$ for rank. We have
$$
 K(M)=\left\{x:\sum_{i\in F}|x_i|\le r(F)
                \text{ for every nonempty }F\subseteq E\right\}.
 \tag{1}
$$
Inclusion in the displayed set is clear. To maximize a linear functional, sort coordinates by decreasing absolute coefficient. Greedily adding independent elements obtains a basis attaining the rank bound on every prefix. With signs chosen according to the coefficients, this attains the upper bound obtained by expressing the functional as a nonnegative combination of signed prefix sums. This proves equality by support functions. In particular $K(M)$ has interior since $M$ has no loops.

We use response vectors $y$, so the illuminating motion at $x$ is $x-ty$ for small $t>0$. At a signed basis $B$ with signs $\sigma_i$, call $F$ tight if $|B\cap F|=r(F)$. By (1), a response works exactly when
$$
 \sum_{i\in B\cap F}\sigma_i y_i >
 \sum_{j\in F\setminus B}|y_j|\qquad
          (\varnothing\ne F\text{ tight}).
 \tag{2}
$$
Indeed the finitely many slack inequalities stay slack, while the left side minus the right side is the negative directional derivative of the absolute sum. The singleton tests require the signs on $B$ to be correct. It suffices to illuminate all signed bases, since any convex combination containing an illuminated point with positive coefficient is illuminated by the same direction. This also applies to a signed independent set extended to a signed basis: each tight set for the independent set meets the basis in exactly the same elements.

Proceed by induction on $n$. An empty residual matroid uses one empty response for accounting. Direct sums on disjoint coordinates give products. The exceptional matroids give products of intervals and planar diamonds, hence parallelotopes. Their $2^n$ vertices require distinct inward sign orthants in cube coordinates, and the $2^n$ diagonal directions suffice.

If $i,j$ are parallel, bases omitting $i$ are covered by responses for $M\setminus i$ with $y_i=0$: any tight set involving $i$ stays tight after removing $i$ and cannot become empty. For bases containing $i$, contract $i$ and discard all resulting loops to obtain $M'$ on $n'\le n-2$ elements. Use both choices of sign on $i$ with magnitude larger than the sum of all other magnitudes, zeros on discarded coordinates and responses for $M'$ elsewhere. Tight sets containing $i$ pass immediately. A tight $F$ not containing $i$ satisfies $r(F\cup i)=r(F)+1$ by independence of $(B\cap F)\cup i$. Thus $F$ meets no discarded parallel element and is tight in the contraction.

Together the symmetric families use at most $2^{n-1}+2\cdot2^{n'}\le2^n$ vectors. Equality in this upper estimate requires $n'=n-2$ and $M\setminus i$ exceptional. In that case $j$ is a singleton summand after deletion, since any further parallel element would have been discarded. Adding $i$ parallel to $j$ makes $M$ exceptional as well. This completes the reduction to simple matroids.

## 2. Positive density excess

Set
$$
 f(F)=|F|-2r(F),\qquad m=\max_{F\subseteq E}f(F)\ge0 .
$$
This function is supermodular, so its maximizers are closed under union and intersection. First suppose $m>0$. If the largest maximizer $A$ is proper, take the inductive illuminating family on $M|A$ and append all sign vectors on $E\setminus A$ with a common magnitude larger than the sum of the magnitudes on $A$. For any signed basis $B$, the signs outside $A$ can be matched on $B$, and (2) inside $A$ is obtained by extending $B\cap A$ to a basis of $M|A$. For $F\not\subseteq A$ tight,
$$
 |B\cap(F\setminus A)|
 \ge r(F)-r(F\cap A)
 \ge r(F\cup A)-r(A)>\tfrac12|F\setminus A|,
$$
where the strict step uses maximality of $A$. This proves (2). The bound is strict because $M|A$ is simple and has positive excess, hence is not exceptional.

We now handle $A=E$ by a random covering with alteration. Write $r=r(E)$ and $k=n-r$, so $k>r\ge2$ by simplicity and $k\ge3$. A random response has independent fair coordinate signs and magnitudes $3^{-1},\dots,3^{-n}$ assigned in random priority order, earlier being larger. Include its negative as well.

Fix a basis $B$. Each $j\notin B$ has a unique fundamental circuit in $B\cup j$, and the set $D_j$ of its other elements has size at least two by simplicity. If for every $j$ some member of $D_j$ precedes $j$, the first element in every nonempty tight set belongs to $B$: otherwise the first $j$ would have $D_j\subseteq B\cap F$ since $B\cap F$ spans $F$. Thus (2) holds if signs match, since the first magnitude dominates all later ones together.

Generate order by independent uniform $[0,1]$ times $U_i$, smallest first. Conditional on the times in $B$, the probability of this event is
$$
 \prod_{j\notin B}\left(1-\min_{i\in D_j}U_i\right).
$$
The factors are nonnegative and coordinatewise decreasing, so the expectation is at least the product of their expectations, each $|D_j|/(1+|D_j|)\ge2/3$. For completeness, the product inequality follows by iterating the two-function inequality: on one variable the covariance is half the expectation of the product of the differences on two independent copies, and conditioning gives induction over variables. Thus a random pair covers a prescribed signed basis modulo overall negation with probability at least
$$
 p=2^{1-r}(2/3)^k,\qquad
 C=2^{n-1}p=(4/3)^k .
$$

Take $J=\lfloor 2^{n-1}(1-1/C)\rfloor$ independent random pairs, then add one pair for each remaining signed basis modulo negation (one may use the basis point and its negative). The expected number added is at most
$$
 2^{r-1}\binom{2k-1}k \exp(1-C+p)
 \ <\ \frac{2^{n-1}}C .
 \tag{3}
$$
Indeed $n\le2k-1$, and the miss probability is at most $e^{-pJ}$. For the strict inequality use $p\le4/27<1/5$ and
$$
 C-1-\log\left(C\,2^{-k}\binom{2k-1}k\right)>1/5\qquad(k\ge3).
$$
For $k=3,4$ the rational check
$\sum_{j=0}^5(C-1-1/5)^j/j!>C\,2^{-k}\binom{2k-1}k$ suffices. From $k\ge4$ the displayed left side increases by at least $C/3-\log(8/3)>0$, using the ratio of successive binomials. Consequently an outcome exists with fewer than $2^{n-1}$ pairs.

## 3. Zero excess and the antipodal owner rule

Now assume $m=0$. Call $F$ critical when $|F|=2r(F)$. If no nonempty set is critical, every choice of unit magnitudes and signs correct on $B$ passes (2). Outside the free-matroid case every basis omits a coordinate, so after deleting any one antipodal pair of full signs an extension remains, since the two opposite full signs cannot both agree on the nonempty $B$.

Otherwise take a maximal chain in the lattice of critical sets, from the empty set to the largest one:
$$
 \varnothing=A_0\subsetneq A_1\subsetneq\cdots\subsetneq A_t,\qquad
 D_j=A_j\setminus A_{j-1}.
$$
Each block $D_j$ has positive even size. Every critical $F$ is a union of blocks, since $A_{j-1}\cup(A_j\cap F)$ is critical and lies between $A_{j-1}$ and $A_j$. Also $|D_1|\ge4$ by simplicity. The leftover coordinates form $D_{t+1}=E\setminus A_t$, possibly empty.

On each of the first $t$ blocks select an **owner**, one coordinate of the block, as a function of its full sign vector invariant under simultaneous negation. Require that for any subset $T$ of exactly half the block, any prescribed signs on $T$ can be extended so that the owner belongs to $T$. On $D_1$ we further exclude one fixed antipodal pair of block signs, retaining this property.

Here is the construction. On a two-element block let the owner be the first coordinate for equal signs and the second otherwise. On a block of size $2a\ge4$, identify signs with bits modulo two and take the quotient by simultaneous complementation. This is the vector space of dimension $2a-1$ over $\mathbb F_2$, with the images of the first $2a-1$ coordinate flips as a basis. Order this quotient cyclically by the reflected Gray code
$$
 g(i)= i\mathbin{\mathrm{xor}}\lfloor i/2\rfloor,
 \qquad 0\le i<2^{2a-1},
$$
using binary expansions in that basis. Consecutive entries, including the wrap, differ by one basis vector (increment changes the trailing ones and the first preceding zero, which cancel in pairs in the displayed xor). The owner of a quotient vertex is the coordinate flipped on the outgoing edge.

The images of the sign extensions of a fixed assignment on $T$ form an affine $a$-flat: varying the other $a$ bits gives an injective affine map into the quotient, since $T$ is nonempty. This is a proper subset, hence has an outgoing edge on the cycle; that edge must flip a coordinate in $T$. Even if the vertex $g(2^a)$ is forbidden as the source, another allowed outgoing edge exists. Otherwise there would be just one outgoing edge, and the flat would be a contiguous cyclic interval of $2^a$ vertices ending at that vertex. But $g(1),\ldots,g(2^a-1)$ are all the nonzero vectors of the first $a$ coordinate subspace and affinely span it for $a\ge2$ (their size exceeds $2^{a-1}$). The next vertex $g(2^a)$ lies outside this subspace. This rules out the interval and proves the claimed owner property, including the exclusion on $D_1$.

## 4. Weights and conclusion

For each full sign vector $\tau$ except those with the forbidden restriction on $D_1$, take
$$
 y_i=\tau_i(1+\varepsilon j+\varepsilon^2 h_i),\qquad i\in D_j,
$$
where $h_i=1$ precisely for owners and is zero otherwise, with no owner in the leftover block. These responses form an antipodally symmetric family of cardinality strictly less than $2^n$.

Given a signed basis $B$, extend its signs to $\tau$ using the owner property on all blocks which $B$ bisects. This is possible independently on the blocks. On $D_1$ we have $|B\cap D_1|\le |D_1|/2$, so if $B$ does not bisect $D_1$ we can still avoid the forbidden pair.

To check (2), a tight $F$ which is not critical has strictly positive constant term in the required difference. For a critical tight $F$ the constant term vanishes. Put
$$
 b_j=2|B\cap F\cap D_j|-|F\cap D_j|\qquad(1\le j\le t).
$$
Their sum is zero, and every prefix sum is nonpositive since $F\cap A_j$ is critical and $B$ is independent. Thus the linear coefficient $\sum_j j b_j$ is nonnegative, and is zero only when all $b_j$ vanish. In this last case $B$ bisects every participating block, so each contributes $+1$ to the quadratic coefficient by the owner rule. There is at least one such block. Taking $\varepsilon>0$ sufficiently small works simultaneously for the finitely many tests. This completes the proof. $\square$

## Context

The ambient conjecture concerns arbitrary convex bodies. [Sun and Vritsiou, Theorems 1, 2, 5 and Proposition 3](https://arxiv.org/pdf/2407.11331#page=3) treat real unconditional bodies in dimensions three and four, appropriate large coordinate cubes, and bodies with no zero coordinates at extreme points. [Davis's illumination project](https://itsdavis.com/solved-conjectures/results/illumination-smooth-planar-products/cubical-projections/) includes near-parallelotope projections and a separate [smooth product result](https://itsdavis.com/solved-conjectures/results/illumination-smooth-planar-products/proof/). Their hypotheses differ from the rank-inequality hypothesis here. Permutation-invariant results already cover uniform matroids. In contrast, the present theorem also applies to the signed spanning-forest polytopes of complete graphs in arbitrarily high dimensions: the ranks are far below ambient dimension and the triangle circuits preclude full coordinate permutation symmetry. No assertion about general unconditional bodies is intended.
