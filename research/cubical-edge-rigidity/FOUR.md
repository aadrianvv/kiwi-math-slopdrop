# The dimension-four equality case via link determinants

Research draft. Proposed proof, pending external review.

**Theorem.** Let $X$ be a finite pure cubical $3$-complex with the common-face intersection property, ridge-connected facets, and vertex links which are simplicial normal pseudomanifolds without boundary. Write $V=f_0(X)$ and $E=f_1(X)$. Then
$$
 2E-5V+16=0
 \quad\Longleftrightarrow\quad
 X\text{ is combinatorially stacked}.
$$
Thus the [higher-dimensional equality classification](EQUALITY.md) extends to $D=4$. In particular it applies to the boundary of any convex cubical $4$-polytope. It does not assert that an arbitrary realization admits geometric uncappings. Together these cases give the equality characterization in the combinatorial sense suggested by [A. Schwartz, *Constructions of Cubical Polytopes*, p. 33, after Conjecture 2.24](https://webdoc.sub.gwdg.de/ebook/dissts/Berlin_TU/Schwartz2004.pdf#page=45), for the unrounded linear bound and in particular at the vertex counts of capped polytopes. No rounded inequality for other vertex counts is claimed. In particular, for a convex cubical $D$-polytope, $D\ge4$, equality in **any one** unrounded lower bound for $f_i$ with $1\le i\le D-1$ is equivalent to combinatorial stacking. Indeed, the [Perles reduction](PROOF.md#5-all-the-numerical-face-bounds) bounds each such $f_i$ below by an affine function of the edge count with strictly positive slope, so a strict edge excess is also a strict excess in every face bound.

The numerical polytope bound and the underlying generic facet-determination argument are due to [C. Folkerts, *Face numbers of cubical polytopes*, Theorem 1.1 and Lemma 2.1](https://github.com/caiusfolkerts/cubical_lower_bound/blob/99eebcc7ea45b1bc2638160db1100941a4ff77a9/paper.pdf), [Palomar registry, 6 December 2026](https://delphi.science/r/palomar/PALOMAR-2026-12-06-000027). That paper proves attainment by stacking. The issue here is the **converse**. We use the [directed form of the propagation lemma](PROOF.md) so that no bipartition is required.

**Proof map.** Under equality, data satisfying the equations on one cube extend globally. At a vertex $o$, a special extension gives a nonzero scalar for each triangle of the link. Across an edge of that link the ratio of the scalars is a ratio of pinned determinants in a *different* link, at the opposite corner of the corresponding square. Factoring by separating triangles there, a non-tetrahedral piece would give a divisor occurring at only one edge, impossible on a cycle. After this proves stackedness of every link, the remaining four-label divisors force all required three-direction cube graphs to close, even when there is no corresponding $3$-cell. The chart argument then applies.

## 1. Facet freedom and squares

Take independent indeterminates for the entries of $a_v\in\mathbb C^4$ at all vertices, and work over their rational function field (the notation $a_v$ henceforth means the generic vector). The dot denotes the bilinear pairing without conjugation. Use the directed equations
$$
 y_z=a_z\cdot\alpha_w \quad (w\to z),\qquad \alpha_w\in K^4,\quad y_z\in K,
 \qquad K=\mathbb C(a_v:v\in X^{(0)}).
$$
There are two equations per edge. By [the propagation lemma](PROOF.md), restriction to any one facet is injective. All its generic rank assertions hold over $K$ by nonvanishing of minors. On a facet each of the eight scalars can be prescribed freely, and at each vertex its three neighbors give three independent equations on its four-vector. Thus the restricted space on a facet has dimension $16$. Under equality the global kernel has dimension at least $5V-2E=16$, so restriction is an **isomorphism** for every facet.

The local defect inequality in [§1 of the equality argument](EQUALITY.md) works for $D=4,d=3$ without change. Hence each vertex link $L$ has $f_1(L)=3f_0(L)-6$. A simplicial normal $2$-pseudomanifold without boundary is a connected triangulated closed surface, and $3f_2=2f_1$ gives Euler characteristic two. Thus every link is a triangulated $2$-sphere. In this dimension the simplicial lower bound alone does not force stackedness.

At a fixed vertex $o$, write $x_i$ for its neighbors, indexed by vertices of $L_o$. For each link edge $ij$ write $z_{ij}$ for the opposite vertex in the square with edges $ox_i,ox_j$. For a triangle $T=ijk$ of $L_o$ let $u_T$ be opposite $o$ in the corresponding cube, so its three neighbors there are $z_{ij},z_{ik},z_{jk}$. Opposite labels $z_{ij}$ are distinct and different from $o$ by the common-face property. With $y_o=0$, the local equations on the vectors at the $x_i$ are
$$
 a_o\cdot\alpha_{x_i}=0,\qquad
 a_{z_{ij}}\cdot(\alpha_{x_i}-\alpha_{x_j})=0 \quad(ij\in L_o).     \tag{1}
$$
For $n=f_0(L_o)$ these $4n-6$ rows are independent: setting $a_o=e_4$ and $a_{z_{ij}}=(p_i-p_j,0)$ for a generic placement $p_i$ of the link in $\mathbb R^3$ gives the full rank by ordinary generic rigidity of the triangulated sphere, exactly the specialization in the propagation proof. The same statement holds for a triangulated sphere with any independent labels of this type. In particular a solution of (1) is determined by its three vectors on a triangle, by the pinned version of that specialization.

Every solution of (1) occurs in a global solution. Choose any triangle $T=ijk$ and use its three given vectors on the corresponding facet. Set $y_o=0$, use the consistent resulting values for $y_{z_{ij}},y_{z_{ik}},y_{z_{jk}}$, and solve the three equations at $u_T$ for $\alpha_{u_T}$. The opposite direction of the bipartite system on this one facet can be set to zero. Extend by facet freedom and use uniqueness in (1) from the three vectors.

**Square lemma.** Every $4$-cycle of $X$ bounds a square, and opposite vertices of a square have exactly two common neighbors.

Indeed, if $w\ne o$ is adjacent to $x_i,x_j$ with $i\ne j$, then $a_w\cdot(\alpha_{x_i}-\alpha_{x_j})=0$ on all solutions of (1). This would persist at every specialization retaining full row rank, by vanishing of the augmented maximal minors. Use the preceding rigid specialization and the skew motions $\alpha_{x_s}=(A p_s,0)$ for skew-symmetric $A$. Unless $w=z_{ij}$ for the link edge $ij$, the first three coordinates of $a_w$ can be chosen nonparallel to $p_i-p_j$: either free, or the difference for a distinct link edge, generically nonparallel. Some skew $A$ then violates the relation. Thus any such common neighbor is precisely the indicated opposite corner, proving both assertions.

## 2. One scalar per triangle

At $o$ choose a triangle $T_0$. On its cube put all scalar and vector variables zero except $\alpha_{u_{T_0}}$, taken nonzero perpendicular to its three target labels. Extend by facet freedom. The three zero vectors at neighbors of $o$ force all $\alpha_{x_i}=0$ by (1), and hence $y_{z_{ij}}=0$ for every link edge. For every triangle $T=ijk$ we have
$$
 \alpha_{u_T}=\lambda_T\,*(a_{z_{ij}},a_{z_{ik}},a_{z_{jk}}),       \tag{2}
$$
where $*(a,b,c)$ denotes the four signed maximal minors of the three-row matrix, in any fixed ordering.

We detail the transition across $ij$, whose two incident triangles are $T=ijk,T'=ij\ell$. Set $y=z_{ij}$ (here $y$ denotes a vertex), $M=L_y$, and denote the two vertices $x_i,x_j$ of $M$ by $a,b$ when used as indices. Their edge $ab$ has incident triangles $ab u_T,ab u_{T'}$ in $M$. For any edge $pq$ of $M$ let $w_{pq}$ denote the target opposite $y$ in the corresponding square. In particular $w_{ab}=o$. At center $y$ the system (1) has $\alpha_a=\alpha_b=0$, using $a,b$ as vertex indices, and $y_y=0$.

For a triangle $F$ of $M$, let $D_y(M;F)$ be the determinant of the system (1) centered at $y$ after setting the three vectors on $F$ to zero and deleting rows supported entirely there. Explicitly it has four columns for each unpinned vertex $p$, one row $a_y\cdot\alpha_p$ for each such $p$, and one row
$a_{w_{pq}}\cdot(\alpha_p-\alpha_q)$ for each edge outside the three edges of $F$, with pinned terms omitted. It is square and nonzero by the triangle-pinned rank argument of §1.

With only $a,b$ pinned one has $4(f_0(M)-2)$ columns and one fewer row. The right kernel is one-dimensional, and its signed maximal minors give a generator. Indeed for either third vertex $c=u_T,u_{T'}$ the block of four such minors in its columns is, up to signs from orderings,
$$
 D_y(M;abc)\,*(a_y,a_{w_{ac}},a_{w_{bc}}).
$$
This follows by expanding along the three rows supported just on that block: its center row and the two rows to the pins. The other rows and columns give exactly the triangle-pinned determinant. The three labels are those in (2). Thus if $\lambda_T$ is nonzero, so is $\lambda_{T'}$, and
$$
 \frac{\lambda_T}{\lambda_{T'}}
    =\pm\frac{D_y(M;ab u_T)}{D_y(M;ab u_{T'})}.                \tag{3}
$$
All scalars are nonzero by connectedness of the dual graph of $L_o$ and our choice of $T_0$.

**Cycle rule.** For any irreducible polynomial $H$ in the entries of all labels, give a triangle $T$ of $L_o$ the integer $\operatorname{ord}_H(\lambda_T)$. Across each edge the change is given by (3). The set of edges with *odd* change has even degree at every vertex of $L_o$: sum the changes around the cyclic list of triangles at that vertex modulo two. In particular it cannot consist of a single edge.

## 3. Factoring a pinned determinant

Split a triangulated $2$-sphere $M$ recursively along nonfacial $3$-cycles, capping both sides by a triangle. A simple $3$-cycle separates the sphere into two disks, and each nonfacial split strictly reduces vertex counts on both sides. We obtain a tree of pieces with no nonfacial $3$-cycles, called prime pieces here, joined at matching triangles. All edges retain their original labels. Each original triangle lies in one piece. Distinct pieces share at most three vertices: across any splitting step the two sides share precisely the splitting triangle's vertices.

Root at the piece containing the pinned triangle $F$. In each other piece pin the joining triangle towards its parent. Then
$$
 D_y(M;F)=\pm\prod_Q D_y(Q;F_Q),                              \tag{4}
$$
where $F_Q$ is the specified pin in piece $Q$. In a single split, order the variables on the side containing $F$ first, and then those strictly on the other side. Count the rows on the separating triangle on the first side only. The block for the remaining rows on the second side is exactly its determinant with that triangle pinned. This triangular factorization iterates, including when a splitting triangle shares edges with $F$.

**Irreducibility lemma.** For a prime piece $Q$ on $n$ vertices and any pinned triangle $F$, the polynomial $D_y(Q;F)$ is irreducible over $\mathbb C$. It has degree $r=n-3$ in the center vector $a_y$ and degree one in each other vector occurring, exactly the labels of the edges outside $F$.

First consider the graph obtained by merging the three pins into a root and dropping their three mutual edges. It may have parallel edges. It has $r$ other vertices and $m=3r$ edges. For an edge set $S$ let $\rho(S)$ be the ordinary graph rank, the number of vertices minus the number of components with isolated vertices counted. Then
$$
 |S|<3\rho(S)\quad\text{for every nonempty proper edge set }S.   \tag{5}
$$
Indeed a nontrivial component away from the root is simple planar, so satisfies strict inequality, including when it has only two vertices. A component through the root and $s>0$ other vertices unmerges to a simple planar graph on $s+3$ vertices after adjoining the three pinned edges, so it contributes at most $3s$ edges before unmerging. Equality would make the unmerged graph a triangulation in its inherited embedding. Any omitted vertex of $Q$ would lie inside a triangular face of this graph, with some vertex on the other side since $s+3\ge4$, contradicting primeness. If no vertex is omitted, equality already uses all edges. This proves (5).

Put a three-vector $u_p$ at every nonroot vertex and zero at the root. Use an independent three-vector of labels $b_e$ for each edge, and consider the square determinant of the $m$ scalar rows
$$
 b_e\cdot(u_p-u_q),\qquad e=pq .
$$
It is nonzero by §1 applied to $Q$ with center $e_4$. To see irreducibility, form the incidence with a projective nonzero solution $[u]\in\mathbb P^{3r-1}$ to these equations. Over the locus where no edge difference vanishes, the incidence is a vector bundle of fiber dimension $2m$ over a nonempty open subset of projective space, hence irreducible of dimension $3m-1$. If exactly the edges of $S$ have vanishing differences, their equalities impose $3\rho(S)$ independent conditions on $u$, while the fiber dimension increases by $|S|$. The case of all differences zero is impossible by connectivity. By (5) the remaining strata have dimension at most $3m-2$. These dimension counts use only the componentwise equalities of the vectors and one independent linear equation on each remaining edge label.

The determinant hypersurface is exactly the projection of the incidence to the space of $b$'s. Each hypersurface component has dimension $3m-1$, so the closures of the images of the finitely many lower-dimensional strata cannot supply a component. All components must therefore lie in the irreducible closure of the first stratum's image. This proves irreducibility of the zero set. The determinant is linear of degree one in each edge label, ruling out a nontrivial power.

Finally localize at the fourth coordinate of $a_y$. Eliminate the fourth component of each unknown by its center row, obtaining the three-vector determinant above, up to a unit. Its labels are the first three components of $a_{w_{pq}}$ minus its fourth component times the corresponding ratios of $a_y$. This is an invertible variable change over the localized center ring; the extra fourth components are free. Irreducibility thus persists in the localization. The original polynomial is not divisible by the fourth center coordinate, as the specialization at $a_y=e_1$ is nonzero as a polynomial in the other labels. The stated degrees follow from the rows. This proves the lemma.

Return to (3). Only the path between the two pieces carrying the incident triangles contributes to (4) after cancellation. More precisely this path consists of all pieces containing the edge $ab$. Indeed the pieces containing an edge form a connected subtree, by the splitting construction, and each of its nodes has exactly two triangles through that edge. Each such triangle is either an original face or a joining triangle along that path. The two endpoints provided by the original faces may belong to a single node.

At each node of this path the two factors in (3) pin its two **different** triangles through $ab$. Their supports differ. Neither coincides up to scalar with a factor at any other node of this path: the edge labels in a factor determine the piece's entire vertex set. Each vertex is incident to an edge outside the pinned triangle, and the map from edges to opposite labels at this fixed center is injective. No two distinct pieces have the same vertex set. Thus each path factor occurs with order exactly $1$ or $-1$.

## 4. Every vertex link is stacked

Suppose a link $M=L_y$ has a prime piece with $n>4$. Choose any edge $ab$ of the piece. Take $o$ opposite $y$ in its square, so that the special motion based at $o$ gives (3) at center $y$ and this edge $ab$. A path factor from the chosen piece has degree $n-3>1$ in $a_y$. At any other transition for this same base $o$ the center is different, since the opposite labels at $o$ are distinct. Every prime factor in that transition has degree at most one in $a_y$. By irreducibility, our factor therefore has odd change at just one edge of $L_o$, violating the cycle rule.

All pieces of every link are tetrahedral. Reversing the splitting gives exactly a stacked simplicial sphere. In particular its clique and tree properties from [§2 of the equality argument](EQUALITY.md) apply with $D=4$: maximal cliques have four vertices, the tetrahedra of the filling; some triples may still be missing triangles.

We record a consequence of the rank argument. In (1) at any center, vanishing at the three vertices of **any** clique triple forces vanishing everywhere. For a tetrahedron containing the triple, the remaining vector is zero by four independent labels: the center and its three edges to the triple. Continue through the clique tree, since adjacent tetrahedra share a triple.

## 5. Closing a triple without a cube cell

Now fix a vertex $v$ and any maximal clique of its link, denoting its four neighbors by $x_i,x_j,x_k,x_\ell$. Write $z_{pq}$ for the vertex opposite $v$ in the square of directions $p,q$ of this clique. We claim that the three directions $i,j,k$ always give a $3$-cube **graph with its six squares**, even if there is no such $3$-cell.

Apply the cycle rule with **base $o=z_{ij}$**, not $v$. In $L_o$ the edge joining $x_i,x_j$ has center $v$ in (3). The tetrahedral piece of $L_v$ specified by our clique lies on the path for that ratio. Its factor with $i,j,\ell$ pinned is, up to sign,
$$
 H=\det(a_v,a_{z_{ik}},a_{z_{jk}},a_{z_{k\ell}}).               \tag{6}
$$
By §3 its order in this transition is odd. At every other edge of $L_o$ with odd change for $H$, the center must be one of the three other labels in (6), since all determinants now involve four distinct labels including their respective centers.

At $x_i$ the only possible further edge with odd change has center $z_{ik}$. Indeed the center of an edge through $x_i$ in $L_o$ must be adjacent to $x_i$ in $X$. Neither $z_{jk}$ nor $z_{k\ell}$ can be: each has exactly its indicated two common neighbors with $v$ by the square lemma. The cycle rule thus forces an edge $x_i r_i$ in $L_o$ with center $z_{ik}$. In other words $o=z_{ij}$ and $z_{ik}$ have the two common neighbors $x_i,r_i$. Likewise there must be an edge $x_j r_j$ with center $z_{jk}$. These are distinct edges and $r_i,r_j$ are not $x_i,x_j$. If $r_i\ne r_j$, the only remaining possible edge with odd change must join $r_i,r_j$, with center $z_{k\ell}$. In particular $r_i$ is then adjacent in $X$ to $z_{k\ell}$.

The same argument with base $z_{ik}$ produces the same $r_i$ by uniqueness of the second common neighbor of $z_{ij},z_{ik}$, and produces $r_k$ for $z_{ik},z_{jk}$. None of $r_i,r_j,r_k$ is any $x_p$ of the clique: each is adjacent to two different pair labels, and a common neighbor of $v$ and a pair label must be one of the two indicated vertices. If any two of the three $r$'s agree, all agree: the common vertex is adjacent to all three pair labels, so uniqueness of the second common neighbor gives the third equality.

Suppose then that all three differ. The argument with base $z_{ik}$ now also makes $r_i$ adjacent to $z_{j\ell}$. Thus $r_i$ has the four distinct neighbors
$$
 z_{ij},\ z_{ik},\ z_{k\ell},\ z_{j\ell}.
$$
Take the special motion of §2 **based at $v$**. All four scalar targets vanish, hence $\alpha_{r_i}=0$ by independence of the four labels. By symmetry $\alpha_{r_j}=0$ as well (using the bases $z_{ij}, z_{jk}$). At center $z_{ij}$ the link contains the cycle
$$
 x_i,\ x_j,\ r_j,\ r_i,\ x_i
$$
by the four edges of odd change established above. A stacked link graph is chordal: start with a complete graph and add vertices each with a clique of previous neighbors, so any chordless cycle of length at least four would fail at its latest vertex. Consequently the four zero vectors include a clique triple (use also $\alpha_{x_i}=\alpha_{x_j}=0$). The scalar at $z_{ij}$ is zero, so §4 makes all its neighboring vectors zero. But an actual cube through the square of $v$ and $z_{ij}$ has its vertex opposite $v$ adjacent to $z_{ij}$, and that vector is nonzero by (2)–(3). This contradiction proves $r_i=r_j=r_k$.

The common vertex, together with $v$, the three $x$'s and the three $z$'s, gives the required cube graph. These eight vertices are distinct: the four vertices of each square are distinct, the pair labels are distinct, and a pair label cannot equal the third $x$ since it belongs in a square with $v$ as the opposite vertex and an edge between those opposite vertices would violate the common-face property. The common vertex differs from $v$ for the same reason, from the $x$'s as proved above, and from the three $z$'s by adjacency. All six squares have been established.

## 6. Completing the proof

For each ordered four-clique at a vertex, the direction moves of [§3 of the equality argument](EQUALITY.md) are now defined and commute. Indeed the only use there of $3$-cubes in verifying the move rule is that, for every triple, the squares transport a third direction consistently around the square of the other two. The six squares in §5 give exactly this, and after moving along one direction the transported edges still form a clique. Neither an actual $3$-cell for that triple nor a globally chosen system of coordinates is needed.

The rest of [§§3–5 of that argument](EQUALITY.md) works verbatim for $D=4$: the chart faces of dimension at most $D-2=2$ are actual faces, and a distance $3$ or $4$ splits into two positive distances at most $2$, as needed for vertex injectivity. The tetrahedral fillings at the vertices give the same panel pairings and connected chart graph. With $m$ charts and $r$ matched panel pairs, the counts give $2E-5V+16=16(r-m+1)$. The graph is a tree under equality, and removing leaves gives combinatorial stacking. The reverse implication is the ordinary capping count.
