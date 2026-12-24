# Cubical h-positivity from facewise maps to cubes

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r470.md). This is not peer review or formal verification.

Proposed proof, pending external review.

## Statement and scope

Let $X$ be a finite pure $d$-dimensional cubical complex, or more generally the regular cell complex of a cubical poset of rank $d+1$ (with the empty face of rank zero). Suppose $X$ is Cohen–Macaulay over a field $k$. Denote its face numbers by $f_j$. Use the short and long cubical polynomials of Adin, with
$$
 s(t)=\sum_{j=0}^d 2^j f_j t^j(1-t)^{d-j},\qquad
 (1+t)c(t)=2^d+t s(t)+(-2)^d\widetilde\chi(X)t^{d+2}.        \tag{1}
$$
Write $c_i=[t^i]c(t)$.

**Theorem.** If there is a vertex map $X\to\{0,1\}^m$ which restricts on every cube to an isomorphism onto a face of the standard $m$-cube, then $c_i\ge0$ for all $i$. More generally the coordinates may take values in $k$, with the condition that on each facet they describe an axis-parallel box: there are $d$ varying coordinates each taking two distinct values, parametrizing the facet with its ordinary cubical face structure. Global injectivity is not required, nor a bound on $m$.

Thus the result applies to all Cohen–Macaulay subcomplexes of standard cubes and to cubical grid complexes over characteristic zero. There is no shellability assumption. In particular, grid vertices can also be labelled by coordinate parities when each edge is a unit step.

The question for **arbitrary abstract cubical complexes** is [Adin, Question 1](https://fpsac-archive.github.io/FPSAC94/ARTICLES/01Adin.pdf#page=7), also [Stanley, Problem 8(a)](https://math.mit.edu/~rstan/pubs/pubfiles/116.pdf#page=10). Adin proved the shellable case, and [Hetyei, Theorem 4.2](https://fpsac-archive.github.io/FPSAC96/ARTICLES/26Hetyei.pdf#page=10) treats cubical subdivisions of simplicial complexes. [Athanasiadis, Corollary 1.2 and §5.2](https://arxiv.org/pdf/1105.3148#page=12) proves $c_d\ge0$ for general Cohen–Macaulay cubical posets and asks the full question for posets. The condition above is a genuine restriction: it precludes two different directions of a square being linked by a chain of identifications of opposite edges. No assertion for the unrestricted problem is made here.

## 1. A local linearization

Extend scalars to an infinite field if necessary. For each $0\le r\le d$ we construct a common vector space $W$ of dimension $2^d N$, and a subspace $U_v\subseteq W$ at every vertex. On **each** facet $D$, $W$ decomposes as a direct sum of $N$-dimensional spaces indexed by the vertices of $D$. For $v\in D$, $U_v$ is the sum of the spaces indexed by vertices at Hamming distance at most $r$ from $v$ in $D$. The decompositions need not agree between facets.

Choose vectors $\ell_1,\ldots,\ell_m$ in $k^d$ such that any $d$ are independent. Choose an auxiliary space $A$ with invertible endomorphisms $\gamma_1,\ldots,\gamma_m$ satisfying
$\gamma_i\gamma_j=-\gamma_j\gamma_i$ for $i\ne j$. For instance, on the basis $e_S$, $S\subseteq[m]$, take
$$
 \gamma_i e_S=(-1)^{|\{j\in S:j<i\}|}e_{S\mathbin\triangle\{i\}}.
$$
This works in every characteristic. Set $N=\dim A$ and
$$
 W=\bigwedge k^d\otimes A,\qquad
 D_i=(\ell_i\wedge\cdot)\otimes\gamma_i .
$$
These $D_i$ commute and square to zero. For the coordinate vector $x(v)$ of a vertex define
$$
 Z_v=\prod_{i=1}^m(1+x_i(v)D_i),\qquad
 U_v=Z_v\left(\bigwedge^{\le r} k^d\otimes A\right).
$$
All $Z_v$ are invertible. Use as candidate summands on a facet the spaces $Z_w(1\otimes A)$ for its vertices $w$. Relative to any base vertex $v$ the operators $Z_v^{-1}Z_w$ are products of $1+\delta_iD_i$ over subsets of the $d$ varying coordinates, with fixed nonzero differences $\delta_i$ for that base vertex. The subset expansion is triangular: in degree equal to the subset size the leading term has exterior component the corresponding wedge of basis vectors and auxiliary component an invertible multiple of a product of $\gamma_i$. This proves the direct sum assertion and its truncation to Hamming balls, simultaneously for every base vertex.

For any nonempty face $F$ of dimension $j$ set
$$
 U_F=\bigcap_{v\in F} U_v,\qquad U_\emptyset=W .
$$
In a containing facet the summands belonging to $U_F$ are those labels at distance at most $r$ from **all** vertices of $F$. The maximum such distance from a label is $j$ plus the number of differences in the fixed coordinates of $F$. Thus
$$
 \dim U_F = N\,2^j\sum_{m=0}^{r-j}\binom{d-j}{m},                 \tag{2}
$$
zero if $j>r$.

## 2. A two-face complex

Write $\dim\emptyset=-1$, and let $B_F$ be the degree-$d$ homology of the augmented cellular chain complex restricted to cofaces of $F$, with boundary terms outside these cofaces dropped. This is the quotient by the chains of faces not containing $F$. For $F=\emptyset$ use the full reduced chain complex. Write $b_F=\dim B_F$.

For every $F$ the indicated chain complex is exact below $d$. For nonempty $F$ this follows directly from the coface interval. Its proper cofaces $G>F$, indexed with ranks $\dim G-\dim F$, form the nonempty faces of a simplicial poset, since each $[F,G]$ is Boolean. The coface complex is its augmented cellular complex shifted by $\dim F+1$. The incidence signs agree up to reorientation: along every diamond both sign systems have cancelling products, and all saturated chains in a Boolean interval are related by diamond switches. The order complex of this upper interval has vanishing reduced homology below $d-\dim F-1$ by Cohen–Macaulayness (use the link of a saturated flag up to $F$). This proves exactness, including the case of a facet by the empty-link convention. The empty face case follows from Cohen–Macaulayness of $X$ itself.

Form the finite double complex with entries indexed by $F\le G$, including the empty face on either side. At bidegree $(f,g)=(\dim F,\dim G)$ take the direct sum of $U_F^*$ over these pairs, and total degree $f-g$. The horizontal differential raises $f$ by one by cellular coboundary within $G$, using the duals of inclusions $U_{F'}\hookrightarrow U_F$ for $F<F'$. The vertical one lowers $g$ by cellular boundary among cofaces of $F$, acting by the identity on coefficients. The two maps commute before the conventional sign on one direction, since both orders give the same terms $F<F'\le G'<G$. Each squares to zero.

Taking vertical homology first leaves only $g=d$, giving the cochain complex with terms
$$
 \bigoplus_{\dim F=f} U_F^*\otimes B_F,\qquad -1\le f\le r.       \tag{3}
$$
We claim it is exact for $f<r$. Take horizontal cohomology first, with $G$ fixed. In a facet containing $G$, split by the vertex labels of §1, using the dual summands. Each label contributes a copy with multiplicity $N$ of the augmented cochains of the subcomplex of $G$ consisting of faces whose vertices all lie in its radius-$r$ Hamming ball. If this has a vertex, it is contractible: it is the union of all coordinate faces based at the nearest vertex of $G$ to the label, with at most $r-b$ free coordinates, where $b$ counts mismatches in the coordinates fixed on $G$. The union contracts linearly to that vertex in a standard realization of $G$. If there is no such vertex only the degree $-1$ term survives. This is also the description for $G=\emptyset$.

Every label has a vertex of its ball in $G$ when $g\ge d-r$, by matching the $g$ free coordinates. Thus horizontal cohomology occurs only at $f=-1,\ g\le d-r-1$, of total degree $f-g\ge r-d$. By the two filtrations of a bounded double complex the total cohomology therefore vanishes below $r-d$, while the vertical-first calculation is concentrated in one row and identifies it with the cohomology of (3) in the shifted degrees. This proves the claim.

## 3. Euler characteristic

For clarity, the top homology dimensions satisfy
$$
 b_F=\sum_{G\ge F}(-1)^{d-\dim G}
$$
by the exactness above. For $0\le j\le d$, put $b_j=\sum_{\dim F=j} b_F$. Then
$$
 \sum_{j=0}^d 2^j b_j u^j(1-u)^{d-j}= u^d s(1/u).
$$
Indeed a $k$-cube has $2^{k-j}\binom kj$ faces of dimension $j$, so its contribution on the left after substitution for $b_F$ is
$2^k(-1)^{d-k}(1-u)^{d-k}$. Also $c_{d+1}=2^d b_\emptyset$ by (1). Successively using $c_i+c_{i+1}=[t^i]s(t)$ gives
$$
 c_{d-r}
 =(-1)^{r+1}2^d b_\emptyset+
   \sum_{j=0}^r(-1)^{r-j}2^j
      \left(\sum_{m=0}^{r-j}\binom{d-j}{m}\right)b_j.              \tag{4}
$$
By (2) and exactness below the last term of (3), $N c_{d-r}$ is precisely the dimension of its last cohomology. This proves all inequalities.

## 4. A useful sufficient condition

Call two edges equivalent if one can get from one to the other by successive moves to an opposite edge of a square. Suppose no cube has two different directions in the same class. Suppose also that the edges in each class can be oriented consistently, so that opposite edges point in the same sense in their square. In characteristic two the orientation assumption is unnecessary. If $d\ge2$, for each class put the cochain equal to one on its oriented edges and zero elsewhere. It is closed on squares, hence is a vertex coboundary by $H^1(X;k)=0$. The resulting coordinates on vertices have exactly the axis-parallel box property in the theorem. For $d<2$ the inequalities are immediate from (1) and connectedness when $d=1$.

## Reviewed companion from the December campaign

Cold-read acyclic-midplane proof valid: simplicial poset of intersection components, upper fibers acyclic and rank-tail homological criterion transfers CM; forest slice excludes top cycle, Euler count exact F_X(x)=F_P(1+x), yields long h-polynomial with nonnegative h(P). Explicit examples embedded in cube already covered by incumbent R470; possible class beyond facewise vertex map not demonstrated. Referee says no package but R470 is actual Adin/Stanley Problem8(a) partial with facewise box maps. This is complementary sufficient condition/explicit formula, not new full closure. See [adin-cubical-acyclic-midplane-intersections](supporting/adin-cubical-acyclic-midplane-intersections.md).
