# A logarithmic gain for avoiding affine and linear flats in grids

AI-assisted research draft. No computer calculation is required. Constants may depend on the fixed dimensions and edge sizes.

## Statements

Fix $1\le k\le r-2$ and $r\le d$. Write $\rho=k/(r-1)$ and $D=N^{d\rho}$. Give each point of $[N]^d$ an arbitrary list of at least
$$
C D/(\log N)^{1/(r-1)}
$$
colors. For sufficiently large $N$ there is a choice from every list such that **every monochromatic set $A$ of size $2\le |A|\le r$ satisfies**
$$
\dim\operatorname{aff} A>\rho(|A|-1). \tag{1}
$$
In particular each affine $k$-flat contains at most $r-1$ points of each color. Taking identical lists and using a largest color class gives
$$
f_{\rm aff}(N,d,k,r)\gg N^{d(1-k/(r-1))}(\log N)^{1/(r-1)}.
$$

For [Green's Problem 74](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=36), take $k=2,r=5$. In every fixed dimension $d\ge5$ this gives
$$
\boxed{\Omega_d\big(N^{d/2}(\log N)^{1/4}\big)}
$$
points with no three collinear and no five coplanar. The bound leaves open the exponent and Green's question about $N^{d-100}$ in large dimensions.

**Scope correction.** [Yi Yu](https://doi.org/10.5281/zenodo.24805449) already gives a simultaneous construction of order $N^{\lfloor2(d-1)/3\rfloor}$ for Green 74, which is stronger when $d=7$ or $d\ge9$. The displayed lower bound improves on that exponent or adds a logarithmic gain at $d=5,6,8$. The general flat and list statements below have a wider parameter range.

There is also a linear version. For $r<d$ there is a subset of $[N]^d$ of size $\gg N^d$ on which the list assertion holds with $\dim\operatorname{span} A-1$ replacing $\dim\operatorname{aff} A$. In the notation for linear flats this gives, for $2\le h<r<d$,
$$
f_{\rm lin}(N,d,h,r)\gg N^{d(r-h)/(r-1)}(\log N)^{1/(r-1)}
$$
by setting $k=h-1$.

[Ghosal, Goenka and Keevash](https://doi.org/10.1007/s00454-026-00853-7) (GGK), Theorems 1.1 and 1.2, prove the displayed subset bounds without the logarithmic gain. Their discussion after Theorem 1.1 credits Lefmann with logarithmic gains for lines and records stronger special constructions. The main application here is to higher dimensional flats. The key is to impose smaller forbidden sets at the same density threshold and deal separately with flats having many grid points. The [earlier Kiwi partial](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/6e2487a6fa9776e64747021a3c648353eadae6fa/partials/wave-8-6-grid-no-five-coplanar/supporting/GRID-PRIOR-BASELINE-AND-LIFT-REDUCTION.md) records the random bound for Green's problem. The [later Kiwi review](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/8f442cbd2b16e3960df9c3d5e67aa454f16c67ce/review/pruned/wave-8-6.md) excluded that partial. The reference point here is GGK.

## The forbidden sets and the contribution from rich flats

Write $b(A)$ for $\dim\operatorname{aff} A$ or $\dim\operatorname{span} A-1$ respectively. Start with the grid in the affine case. In the linear case start with its primitive points, so that distinct points span distinct lines through zero. There are $\gg N^d$ such points since the proportion discarded is at most $\sum_{m\ge2}m^{-d}<1$.

Use as edges the inclusion-minimal sets $E$ with $2\le s=|E|\le r$ and $b(E)\le \rho(s-1)$. Edges have size at least three. They satisfy
$$
b(E)=a_s:=\lfloor\rho(s-1)\rfloor,\qquad
b(J)>\rho(|J|-1)\quad(2\le |J|<s,\ J\subset E).
$$
Indeed, a subset of size $s-1$ has integer dimension strictly greater than $\rho(s-2)$, hence at least $a_s$ since $\rho<1$. In particular $1\le a_s\le s-2$ for every occurring edge size.

Fix a small $\varepsilon>0$ with $r\varepsilon<d/(2(r-1))$. Call an edge rich if its spanned flat contains more than $N^\varepsilon$ grid points. Use the full grid for this test even in the linear case. The required vertex degree bounds for size $s$ are
$$
O(D^{s-1})\quad\text{for all edges},\qquad
O(D^{s-1}N^{-\varepsilon/2})\quad\text{for rich edges}. \tag{2}
$$

For the affine case fix a vertex $v$. Subtracting $v$ gives $s-1$ columns of rank at most $a_s$ with entries in $[-N,N]$. The matrix count of Katznelson as stated in GGK, Theorem 2.1, bounds their number by $O(N^{d a_s})$ since $s-1<d$. For a rich edge append a further column from a point of the flat outside the edge, with the same subtraction. There are at least $N^\varepsilon/2$ choices and the rank stays at most $a_s$. There are now $s\le d$ columns, so the count is $O(N^{d a_s}\log N)$, with the logarithm needed only for equality. This proves (2).

In the linear case count all edges using $s$ columns of rank at most $a_s+1$. There are $O(N^{d(a_s+1)})$ possibilities since $s<d$. For rich edges the extra column yields $O(N^{d(a_s+1)-\varepsilon}\log N)$ possibilities for the original edge. Thus (2) holds for average degrees over the primitive vertices. Discard vertices violating the corresponding bounds with constants large enough that at least half the vertices remain, using Markov's inequality for the finitely many bounds. Pass to the induced hypergraph. Richness continues to refer to the original grid.

## Controlling sets contained in many edges

For $2\le j<s$, the number of nonrich $s$-edges containing any prescribed $j$-set $J$ is
$$
O\big(D^{s-j}N^{-d/(2(r-1))}\big). \tag{3}
$$
If an extension exists, put $b=b(J)$. One can complete the span by specifying $a_s-b$ further grid points from the edge. All outstanding points then have at most $N^\varepsilon$ choices each. The total is at most
$$
O\big(N^{d(a_s-b)+r\varepsilon}\big).
$$
Minimality gives $b\ge \rho(j-1)+1/(r-1)$ by integrality. This proves (3).

For the rich family, we use the codegree reduction idea from [Li and Postle, Section 4.2](https://arxiv.org/abs/2202.02839v3). Replacing many edges by one smaller edge strengthens the coloring constraints. We apply this only to the rich family so that the power saving in (2) pays for a lower replacement threshold. Choose $\eta=\varepsilon/(4r)$ and put $\gamma_s=\varepsilon/2-(r-s)\eta$ for $2\le s\le r$. Keep a separate family initially consisting of the rich edges only. Process its edge sizes $s=r,r-1,\ldots,3$ in descending order. Whenever a set $J$ of size $2\le j<s$ is contained in more than
$$
D^{s-j}N^{-\eta}
$$
current $s$-edges, delete those $s$-edges and insert $J$ into the family. Repeat until there is no such $J$ at that size. Duplicates may be merged.

At the start of stage $s$, the maximum $s$-degree in this family is $O(D^{s-1}N^{-\gamma_s})$. Indeed (2) handles the initial edges. For any vertex $v$, every insertion of a $j$-edge through $v$ at stage $s$ uses up more than $D^{s-j}N^{-\eta}$ distinct $s$-edges through $v$. Thus the number of insertions through $v$ is
$$
O\big(D^{j-1}N^{-\gamma_s+\eta}\big)
=O\big(D^{j-1}N^{-\gamma_j}\big).
$$
Summing over the bounded number of larger sizes proves the induction, including $j=2$. Later stages never add larger edges.

Take the union of the resulting family and all nonrich edges. A proper coloring of this hypergraph suffices for (1) since every original edge still contains a constraint. For some fixed $\delta>0$ its maximum vertex degrees $\Delta_s$ and maximum numbers $\delta_{j,s}$ of $s$-edges through a $j$-set satisfy
$$
\Delta_s\ll D^{s-1},\qquad \Delta_2\ll DN^{-\delta},\qquad
\delta_{j,s}\ll D^{s-j}N^{-\delta}\quad(2\le j<s\le r). \tag{4}
$$
This follows from (2), (3) and the stopping thresholds, with $\delta=\eta$.

## Coloring from lists

For ordinary coloring (4) suffices directly by [Li and Postle, Theorem 1.8](https://arxiv.org/abs/2202.02839v3), since the number of graph triangles through a vertex is at most $\Delta_2^2$. To include arbitrary lists we spell out the partition argument.

Apply [Cooper and Mubayi, Lemma 7](https://arxiv.org/abs/1404.2895) with rank $r$, parameter $\Delta=(C_0D)^{r-1}$ for a sufficiently large constant $C_0$, all $\omega_j=1$, and $f=N^c$ for a sufficiently small fixed $c>0$. The sparsity hypothesis follows from (4). First delete any edge properly containing another, preserving all constraints and (4). The finite family of connected patterns to exclude consists of

* a single graph edge,
* two edges of sizes at least three meeting in at least two vertices, neither containing the other, and
* loose triangles of edges of sizes at least three (each pair meets in one vertex, with three different intersections).

For each pattern $H$ we need a choice of one rooted vertex of the pattern such that at any prescribed image of this root the count of copies is $O(D^{|V(H)|-1}N^{-\delta})$. For graph edges use the second bound of (4). For two overlapping edges, root the first at any of its vertices, use its vertex degree bound and then the codegree bound through the intersection for the second. For a loose triangle start at a vertex of the first edge, choose the second through one prescribed vertex and the third through two. The bounded number of ways to label edges only changes constants. These bounds imply the lemma's required upper bound $\Delta^{(|V(H)|-1)/(r-1)}/f^{|V(H)|}$ by choosing $3rc<\delta$ and $c<d\rho$.

The partition has $O(D/f)$ parts, each inducing a linear hypergraph with no graph edges or loose triangles, hence triangle-free in the sense of [Li and Postle, Definition 1.2](https://arxiv.org/abs/2202.02839v3). Each maximum $s$-degree is $O(f^{s-1})$. Li and Postle's list coloring theorem (Theorem 1.4) therefore allows lists of size
$$
O\big(f/(\log f)^{1/(r-1)}\big)
$$
in each part, using the degree upper bounds rounded up to at least three.

Truncate all lists to the stated size rounded up. Finally assign each color independently and uniformly to one of the parts. With the constant $C$ in the statement sufficiently large, each vertex expects at least twice the required number of colors assigned to its part since $\log f=c\log N$. A Chernoff bound and a union bound over at most $N^d$ vertices ensure sufficient lists everywhere, as $f$ grows polynomially. Coloring the parts separately now works since any crossing edge meets disjoint palettes. This proves both assertions.
