# Paying for the angular Jacobian by a rank profile

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

This geometric lemma concerns an arbitrary bounded full-dimensional
polytope $P$ with $q$ distinct facets. All implicit constants in
the lemma depend only on $d,q$. It applies without a lower bound
on determinants of the facet normals. It will be used with the
[signed-offset integral](VOLUME.md) for typical Poisson cells.

## 1. Statement

Write the outward unit normals as $u_i$ and the positive supports
measured from the average of all vertices as $h_i$. Select a basis
maximizing the absolute determinant of the **normalized** rows
$u_j/h_j$, with fixed tie breaking. For notation put its rows first,
let $B$ be the matrix with their original unit normals as rows,
and let $D=|\det B|$. For the extra rows $i>d$ define
$$
   u_i=\sum_{j\le d} b_{ij}u_j,\qquad
   S_i=\{j:b_{ij}\ne0\},\qquad
   t_i=h_i-\sum_{j\le d} b_{ij}h_j .
$$
The $t_i$ are invariant under translating the reference point.

**Angular lemma.** There is a partition by finitely many descriptors,
their number bounded in terms of $d,q$. On each part, there are
weights $W_i\ge1$, depending on the unit normals and the descriptor
**but not otherwise on offsets**, with
$$
             D\prod_{i>d} W_i\le C_{d,q},\qquad
             h_j\ge c_{d,q}\min_{i:\,j\in S_i}\frac{h_i}{W_i}
                         \quad(j\le d).                              \tag{1}
$$
Every column is covered, and $|t_i|\le(d+1)h_i$. In particular,
for the adjusted variables $r_i=|t_i|/W_i$, put
$$
              w_j=\min\big(1,\min_{i:\,j\in S_i} r_i\big).
$$
Up to a rigid motion, $P$ contains a box of side lengths $c w_j$.
The descriptors for fixed normals are decided by finitely many
polynomial sign tests in the offsets, allowing equality.

The determinant factor matters. In the signed-offset integral,
splitting into signs and changing $t_i$ to $r_i$ gives weight
$D\prod W_i$ rather than introducing uncontrolled inverse angular
powers. The descriptor is determined inside the original integral;
the change on a given part uses its own fixed weights.

## 2. The normalized matrix

Put
$$
             A_{ij}=b_{ij}h_j/h_i,\quad i>d,\ j\le d .
$$
The entries have absolute value at most one by basis maximality.
This proves the bound on $|t_i|$ and gives in $P$ the parallelotope
$$
             |\langle u_j,x-z\rangle|\le h_j/d,\quad j\le d,         \tag{2}
$$
where $z$ is the vertex average. Also for each $j$ some entry
$A_{ij}<-1/(L+1)$ with $L=\binom qd$. In fact the coordinate
$\langle u_j,x-z\rangle/h_j$ has mean zero over at most $L$
vertices and is at most one. Thus it is everywhere at least
$-(L-1)$; the point with this coordinate $-(L+1)$ and the others
zero must violate some extra row.

Use the compact set of matrices with entries in $[-1,1]$ having
in every column an entry of absolute value at least $1/(L+1)$.
It admits a finite collection of representative matrices $R$
in this set, with associated open balls covering it, such that
whenever $A$ lies in the ball for $R$, every nonzero square minor
of $R$ has the corresponding minor of $A$ bounded away from zero
in absolute value by a fixed positive constant. Indeed use
continuity at each candidate center for its finitely many nonzero
minors and pass to a finite subcover. Choose the first applicable
ball. We use only persistence of **nonzero** minors, not preservation
of zeros.

Write
$$
          \rho_i=-\log h_i\quad (i>d),\qquad
          \ell_j=-\log h_j\quad (j\le d).
$$
Order rows by increasing $\rho_i$ and columns by decreasing $\ell_j$,
permuting all the matrices together, breaking ties consistently.
These permutations, the representative and the basis form the
descriptor. In this notation
$$
                    b_{ij}= e^{\ell_j-\rho_i} A_{ij}.                \tag{3}
$$

## 3. Pivots and their cost

Factor the permuted representative as $R=L_0 P_0 U_0$ where $L_0$
is invertible lower triangular, $U_0$ invertible upper triangular
and $P_0$ a rectangular partial permutation matrix. For example,
take the leftmost nonzero column, its highest nonzero entry as
pivot, and clear downward by row operations and to the right by
column operations. Repeat after removing that row and column.
Inverting the operations, including diagonal rescalings, gives
the factorization. Call the ones in $P_0$ pivots.

In any rectangle consisting of an initial set of rows and an
initial set of columns, the rank of $R$ is exactly the number
of pivots in the rectangle. Moreover the submatrix on those
pivot rows and columns is nonsingular, and those rows span the
rectangle's row space. This follows by truncating the triangular
factors: no outside pivot contributes. The restriction to the
pivot rows and columns then has two invertible triangular factors
and a permutation between them.

For a pivot $(i,j)$ use the rectangle of **all** rows through
column $j$ and its predecessor through the preceding column.
In each rectangle take the square minor on its pivot rows and
columns, but evaluate it in $b$. Define $v_i$ as the ratio of
the absolute value for the first rectangle to that for its
predecessor, with empty minor one. Both minors are nonzero by
the ball property and (3). In particular,
$$
             c e^{\ell_j-\rho_i}\le v_i\le C e^{\ell_j-\rho_i}.     \tag{4}
$$
Indeed the row and column factors in (3) cancel except at $i,j$,
and the indicated minors of $A$ are bounded above and away from
zero. Put $W_i=\max(1,v_i)$ on pivot rows and $W_i=1$ elsewhere.
These are computed entirely from the descriptor and the raw
coefficients $b$.

A separate minor controls the product of the positive costs.
Let $\mathcal P_+$ consist of the pivots with
$\ell_j-\rho_i>0$, and let $I,J$ be their row and column sets.
Then
$$
                         \det R_{I,J}\ne0.                          \tag{5}
$$
To see this, expand the minor of $L_0 P_0 U_0$ by Cauchy–Binet.
A nonzero summand chooses $|I|$ pivots. Their increasing list of
row indices must be componentwise at most the list from $I$ by
lower triangularity; their increasing list of columns must likewise
be at most the list from $J$ by upper triangularity. Hence the sum
of their weights $\ell_j-\rho_i$ is at least the sum for
$\mathcal P_+$. But any different set of the same size would omit
a strictly positive weight for a nonpositive one and have smaller
sum. The unique remaining summand is nonzero, being a product of
two principal triangular minors and a sign. This also covers the
empty selection with determinant one.

By (5) the corresponding minor of $A$ has absolute value at least
a fixed $c>0$. The absolute minor of $b$ is at most $1/D$:
it is the absolute determinant after replacing the indicated rows
of $B$ by the chosen extra unit normals, divided by $D$.
Using (3) gives
$$
       c\exp\!\Big(\sum_{\mathcal P_+}(\ell_j-\rho_i)\Big)
                          \le |\det b_{I,J}|\le D^{-1}.
$$
Together with (4) this proves the product bound in (1).
It does not require every individual large coefficient to be
accounted for by a distinct large singular value.

## 4. Covering each coordinate

Fix a column $j$. If a row $i$ with $\rho_i\ge\ell_j$ has
$R_{ij}\ne0$, then $b_{ij}\ne0$ and $h_i\le h_j$, which suffices.
Otherwise this nonzero column has a nonzero entry in the initial
rectangle of rows $\rho_i<\ell_j$ and columns $\ell_{j'}\ge\ell_j$.
Its pivot rows span the rectangle's row space. Thus some pivot
row $i$ in it has $R_{ij}\ne0$. The pivot in that row is in a
column $j'$ with $\ell_{j'}\ge\ell_j$, so
$$
              W_i\ge c e^{\ell_{j'}-\rho_i}\ge c h_i/h_j .
$$
The nonzero entry persists in $b$, proving the remaining bound
in (1).

Finally, (2) contains a centered ellipsoid with semiaxes the
singular values of $B^{-1}\operatorname{diag}(h_j)/d$.
In decreasing order they are at least the ordered $h_j$ divided
by $d\sqrt d$, because $\|B\|\le\sqrt d$. This ellipsoid contains
the claimed rotated box. The same reasoning gives the box of
side lengths $c h_j$ before substituting the lower bounds from
(1).

For fixed normals, the vertex list and its average are described
by finitely many polynomial tests: intersect each independent
$d$-tuple and test feasibility and coincidences. Ordering the
positive supports, comparing normalized determinants and checking
the representative balls all use polynomial comparisons after
clearing denominators. The orderings of their negative logarithms
require only comparisons of the supports. This proves the final
descriptor assertion.
