# A further boundary case of the fixed-vertex lower bound

Research draft. Proposed proof, pending external review. This note uses [the two-form injection](MODIFIED-G.md) and [the rigidity result](PROOF.md). We prove a face-number comparison, **not** full modified-$g$ nonnegativity in the added range.

**Theorem.** Let $s\ge3$, $d=2s$, and let $\Delta$ be a $(d-1)$-dimensional $\mathbb F_2$-homology sphere with $n$ vertices, all of whose missing faces have dimension at most $s-1$. Then
$$
 f_j(\Delta)\ \ge\ f_j(S(s-1,2s-1,n))\qquad(0\le j\le 2s-1).
$$
Thus, together with the two-form injection result, [Nevo's Conjecture 1.4](https://arxiv.org/pdf/0810.5487#page=3) holds for $i\ge(d-2)/2$ in sphere dimension $d-1$ (the remaining $d=4,i=1$ case is classical, by Davis–Okun and Gal, as recalled by Nevo in §3). The same $h$-comparison holds except possibly at the single middle index $s$. When $s=3$ it holds at that index too.

## 1. Strictness at the second entry

We first prove $g_2>g_1$. Put $r=d+1$. The graph is generically $r$-rigid; moreover even each vertex star is generically $r$-rigid. Indeed a vertex link is a sphere of dimension $d-2$, with the same bound on missing faces. Since $d-1\ge5$ and $s-1\le(d-1)-3$, the $j=2$ case of [the two-form theorem](MODIFIED-G.md) gives generic $d$-rigidity for its graph by the syzygy argument [here](ITERATION.md), §3, applied to the link with two forms beyond its parameters. Coning gives the claim. Closed neighborhoods of adjacent vertices have at least $r$ vertices in common: the two vertices and the vertices of their edge link, a $(d-3)$-sphere with at least $d-1$ vertices.

Suppose $g_2=g_1$, so that the entire graph is independent in the $r$-dimensional generic rigidity matroid: the edge count is exactly $rn-\binom{r+1}{2}$. For two rigid induced subgraphs on sets $A,B$ with at least $r$ vertices in common, their union is rigid by gluing. Indeed a difference of two trivial motions which vanishes at $r$ affinely independent points is zero. Independence then forbids any edge from $A\setminus B$ to $B\setminus A$, since this would already be in the rigid closure of the union.

Consequently the graph is chordal. Otherwise take an induced cycle $v_1,\ldots,v_k$ of length at least four. The union of the closed neighborhoods of $v_1,\ldots,v_{k-3}$ is rigid by successive gluing, and overlaps the closed neighborhood of $v_{k-2}$ on at least $r$ vertices. But $v_{k-1}v_k$ is an edge between the two exclusive parts.

On the other hand, no set of at most $r$ vertices separates the graph. If $C$ did so, write the sphere as a union of the two induced complexes on $C$ together with the vertices on the respective sides. Neither carries top homology: the only nonzero top cycle modulo two uses all facets. Mayer–Vietoris gives
$$
 \widetilde H_{d-2}(\Delta[C];\mathbb F_2)\ne0.
$$
For $|C|<d$ this is impossible by size. At $|C|=d$ it requires the boundary of the simplex without the simplex itself, contrary to the missing-face bound. For $|C|=d+1$, represent a putative $(d-2)$-cycle as the boundary, in the full simplex on $C$, of a collection of $d$-subsets $C\setminus\{v\}$, recording their coefficients as $\epsilon_v\in\mathbb F_2$. For each minimal nonface $M\subset C$, the coefficient at $C\setminus\{u,v\}$ must vanish whenever $u,v$ are distinct members of $C\setminus M$. Thus $\epsilon_u=\epsilon_v$ there. Each $C\setminus M$ has size at least $s+1>|C|/2$, so the common coefficient is the same for all such sets. By adding the boundary of the full simplex if necessary, make that coefficient zero. All remaining $d$-subsets in the collection are faces, so the cycle already bounds in $\Delta[C]$, again impossible.

Finally $n\ge d+3$ by [Goff–Klee–Novik, Theorem 3.1](https://sites.math.washington.edu/~novik/publications/missing-faces.pdf#page=5), and an independent graph in dimension $r$ has no clique larger than $r+1$. Thus this chordal graph is not complete. It has a simplicial vertex: its closed neighborhood is a clique, hence its at most $r$ neighbors separate it from a nonneighbor. For completeness, any noncomplete finite chordal graph has two nonadjacent simplicial vertices, by induction. Take an inclusion-minimal separator between two nonadjacent vertices. It is a clique: two nonadjacent members of the separator would give two shortest paths between them with interiors in the respective separated components, forming a chordless cycle (minimality makes every separator vertex adjacent into each of the two components). In each component together with the separator one finds a simplicial vertex outside the separator, immediately if complete and otherwise by induction since the separator is a clique. These vertices are simplicial in the original graph. This finishes the contradiction proving strictness.

## 2. A cyclic-vector lemma

Let $B$ be a commutative standard graded algebra over an infinite field, with $V=B_1$ finite dimensional. Suppose that $j\ge2$ and $Z\in B_{j-1}$ gives an isomorphism $V\to B_j$ by multiplication. Then
$$
 \dim B_{j+1}\le\dim V.                                      \tag{1}
$$

Define a symmetric $j$-linear operation $L$ on $V$ by
$$
 ZL(x_1,\ldots,x_j)=x_1\cdots x_j .
$$
Its values span $V$. Let $U$ be the unital associative subalgebra of $\operatorname{End}(V)$ generated by $T_A:x\mapsto L(x,A)$ with $A$ a list of $j-1$ vectors. Every $U$-submodule is an ideal of the operation $L$, since $L$ is symmetric.

Two distinct maximal proper submodules cannot give isomorphic simple quotient modules. If they did, the simultaneous quotient by their intersection would be $S\oplus S$ for some simple $S$: the two maximal submodules sum to $V$. Each summand and the diagonal are submodules, hence ideals of the descended operation. Mixed products of inputs from the two summands vanish. A product of inputs from the first summand alone equals the product after replacing just the first input by the corresponding diagonal vector, since $j\ge2$. It thus belongs to both the diagonal and the first summand, so is zero. The same holds for products from the second summand, contradicting that the values span.

There are only finitely many isomorphism types of simple quotients of $V$, since each occurs in any composition series of this finite-dimensional module. Thus there are only finitely many maximal proper submodules. Choosing $e$ outside their union gives $Ue=V$.

For each linear functional $\lambda$ on $B_{j+1}$ set
$$
 H_\lambda(x,y)=\lambda(Zxy).
$$
Each $T_A$ is self-adjoint for this symmetric form by commutativity of products in $B$. No nondegeneracy is assumed. Thus $H_\lambda(e,\cdot)$ determines $H_\lambda$ by moving words in the generators from one slot to the other and using $Ue=V$. The form determines $\lambda$, since $B_{j+1}=VB_j=Z V V$ in the sense of linear spans. This proves (1).

## 3. The comparison

For $\Delta$ put $a=g_1=n-d-1$. By [the two-form theorem](MODIFIED-G.md), $g_j\ge a$ up to $j=s-1$ and $g_j\ge g_2$ for $2\le j\le s-2$. In particular the latter range has $g_j\ge a+1$ by §1.

Each vertex link satisfies the two-form theorem at indices $1,s-1$ (socle degree $2s-1$ and cap $s-1$). Sum over vertices and use [McMullen's identity, as in Novik–Zheng, Lemma 2.6](https://arxiv.org/pdf/2604.16905#page=6), to get
$$
 s g_s+(s+2)g_{s-1}\ \ge\ 2g_2+2s g_1 .                     \tag{2}
$$
If $g_{s-1}=a$, the two-form injection from degree one to degree $s-1$ in the quotient by $d+1$ generic forms is an isomorphism. Its Hilbert function is the ordinary $g$-vector through degree $s$. Applying (1) would give $g_s\le a$, contrary to (2) and §1. Therefore $g_{s-1}\ge a+1$ too.

Let $[u]=1+t+\cdots+t^u$. The model $S(s-1,2s-1,n)$ is the join of two boundaries of $(s-1)$-simplices and a cycle of length $n-2s$. Its $h$-polynomial is
$$
 [s-1]^2(1+(a-1)t+t^2).
$$
Multiplying by $1-t$ gives ordinary $g_j$ equal to $a$ at $j=1$, $a+1$ at $2\le j\le s-1$, and $a-1$ at $j=s$. Write $D_j$ for the difference of the ordinary $g_j$ of $\Delta$ and the model. We have $D_j\ge0$ for $j<s$, and (2) gives
$$
 s D_s+(s+2)D_{s-1}\ge2D_2.
$$
Thus $D_s+2D_{s-1}\ge0$. For $s=3$ this even gives $D_s+D_{s-1}\ge0$.

By symmetry and summing initial segments, all $h$-differences are nonnegative except possibly at $s$, and the sum of the differences at $s-1$ and $s$ is nonnegative. In the change of coordinates
$$
 f_{b-1}=\sum_{j=0}^b \binom{d-j}{d-b} h_j
$$
the coefficient at $s-1$ is at least that at $s$. Hence every required face-number inequality holds.