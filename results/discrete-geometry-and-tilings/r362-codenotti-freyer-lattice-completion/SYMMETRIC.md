# Simultaneously lattice reduced and lattice complete: symmetric examples in dimensions 3 and 4

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Companion to the [explicit completion algorithm](PROOF.md).

G. Codenotti and A. Freyer, [*Lattice reduced and complete convex bodies*](https://doi.org/10.1112/jlms.12982), J. Lond. Math. Soc. (2) **110** (2024), e12982, Question 5.3, ask about bodies having both properties, in particular origin-symmetric examples above dimension two. The final paragraph specifically seeks even one nonsimplex above dimension two. Here are a one-parameter family of three-dimensional examples and a four-dimensional example. This answers that existence request; it does **not** establish existence separately in every dimension.

For an origin-symmetric polytope $P$ and a lattice $L$ write
$$
 \mu=\min_{0\ne x\in L}\|x\|_P,\qquad
 \nu=\min_{0\ne u\in L^\star}h_P(u),
$$
where $\|\cdot\|_P$ is the gauge and $h_P$ the support function. Its lattice diameter is $2/\mu$ and its lattice width is $2\nu$. The following sufficient tests are elementary.

1. If every facet of $\mu P$ contains a lattice point in its relative interior, $P$ is lattice complete. Indeed for any larger convex body $Q\supsetneq P$ choose a facet $F$ of $P$ violated by a point of $Q$. For $x\in L\cap\mu\operatorname{relint} F$, the difference $2x/\mu$ is in $\operatorname{relint}(2F)$, and is interior to $Q-Q$. Otherwise a supporting hyperplane there would have to be the facet hyperplane of $2F$ for $2P=P-P$, but the violating point minus a point of $-F$ crosses that hyperplane. This strictly increases the diameter.
2. If each vertex of $P$ is uniquely exposed by a minimizer of $h_P$ on $L^\star\setminus\{0\}$, $P$ is lattice reduced. Every strictly smaller convex body misses a vertex, decreasing the width in the corresponding minimizing direction.

These tests allow arbitrary, not necessarily symmetric, competitors.

## Three dimensions: a family of skew cubes

Take $0<t\le1$, $P=[-1,1]^3$, and $L=M^{-1}\mathbb Z^3$ where
$$
 M=\begin{pmatrix}
 2&-t&t-4\\ t-4&2&-t\\ -t&t-4&2
 \end{pmatrix}.
$$
Equivalently one can take the polytope $MP$ and lattice $\mathbb Z^3$. Write
$$
 A=(2-t)^2,\quad B=A+12-2t,\quad C=A+4+2t,\quad
 D=6t^2-24t+56.
$$
Then $0<A<C<B$, $\det M=-D$, and
$$
 M^{-1}=-\frac1D
 \begin{pmatrix}A&B&C\\ C&A&B\\ B&C&A\end{pmatrix}.
$$

First, $L^\star=M^T\mathbb Z^3$. If $\|M^Tk\|_1\le6$, then $\|k\|_\infty\le6B/D<2$ since $2D-6B=6(t-1)^2+10>0$. Thus nonzero candidates use coefficients in $\{-1,0,1\}$. Up to global sign and cyclic permutation the coefficient patterns and resulting $\ell_1$ norms are
$$
\begin{array}{c|ccccc}
 k &(1,0,0)&(1,1,0)&(1,-1,0)&(1,1,1)&(-1,1,1)\\ \hline
 \|M^Tk\|_1&6&8-2t&12-2t&6&14-4t
\end{array}
$$
Therefore $\nu=6$. Each row of $M$ has one positive and two negative entries, and the sum of the three rows is $(-2,-2,-2)$. These four minimizers and their negatives meet every open orthant, uniquely exposing every vertex.

For completeness $\mu=(B-A)/D$. Indeed a difference of two columns of $M^{-1}$ attains this $\ell_\infty$ norm, in just one coordinate since $A<C<B$. If $\|M^{-1}k\|_\infty\le(B-A)/D$, every row of $M$ has absolute sum $6$, so $\|k\|_\infty\le6(B-A)/D<2$. Among nonzero $\{-1,0,1\}$ vectors, a constant sign on the support gives norm at least $B/D$; a mixed sign on all three positions gives norm at least $(B+C-A)/D$ by putting the minority sign at coefficient $A$ in one row. The only other case is a difference of two basis vectors. Cyclic shifts and global sign supply all six relative facet interiors.

At $t=1$ this uses the classical octahedral packing lattice: the determinant of $M^T/6$ is $-19/108$, and after sign and cyclic permutation the generating triple is $(3,-2,1)$ as in [*Lattices and packings of convex bodies*, §3.2](https://aaltodoc.aalto.fi/bitstreams/a3604d04-c6d6-409e-ba81-be4983efcd67/download#page=60). No packing optimality is used here. Distinct $t$ give inequivalent pairs even up to simultaneous coordinate change and rescaling of the body: the transference product $\mu\nu=6(12-2t)/(6t^2-24t+56)$ is strictly increasing on $(0,1]$ (the derivative has the sign of $12t^2-144t+176$).

## Four dimensions: the 24-cell

Use
$$
 P=\{x:\|x\|_\infty\le1,\ \|x\|_1\le2\},
 \qquad L=\mathbb Z^4+\tfrac12\mathbf1\mathbb Z.
$$
One has $\mu=1$: any nonzero integral point has sup norm at least one, and any point in the other coset has $\ell_1$ norm at least two. The eight signed coordinate vectors lie in the relative interiors of the coordinate facets, and the sixteen sign vectors divided by two lie in the relative interiors of the remaining facets.

The dual lattice consists of integer vectors of even coordinate sum. For any $y$, $h_P(y)$ is the sum of the two largest absolute coordinates, by assigning the $\ell_1$ budget to those two positions. Hence $P$ is the convex hull of $\pm e_i\pm e_j$ for $i<j$. On nonzero dual lattice vectors that sum is at least two; every displayed generator is itself such a minimizing dual vector and uniquely exposes itself. Both tests apply.
