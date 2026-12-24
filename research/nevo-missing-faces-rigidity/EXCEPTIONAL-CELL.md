# A nine-vertex obstruction to the one-exceptional-cell conjecture, and a family

Research draft. Proposed proof, pending external review. Independent of any stress or rigidity result.

**Theorem.** For every $d\ge2k$, $k\ge3$, there is a simplicial convex $d$-polytope on $d+3$ vertices whose boundary $\Delta$ has $g_k=1$ but does not admit the cell complex in [Novik–Zheng, Conjecture 6.1](https://arxiv.org/pdf/2601.10072v2#page=18), also [v1, January 2026](https://arxiv.org/pdf/2601.10072v1#page=17).

The obstruction uses the requirement that intersections be common faces. It does not rule out decompositions with more general intersections. The examples themselves are simple instances of the standard multiwedge construction over a pentagon; we give a direct realization.

## 1. A pentagon with five blocks

Take five disjoint nonempty blocks in the following cyclic order:
$$
 B_1=\{t\},\qquad B_2=T,\qquad B_3=F,\qquad B_4=\{c\},
 \qquad B_5=\{a,b\},
 \qquad |T|=d-k,\quad |F|=k-1 .
$$
There are $n=d+3$ letters. Let $\Delta$ have as minimal nonfaces exactly the unions of consecutive blocks, including the wrap-around pair.

For a convex realization let $H$ be a pentagon with affine facet functions $l_i(x)\ge0$ labeled so that **disjoint** sides have consecutive labels modulo five. This is possible since the disjointness graph of the sides is itself a pentagon. In the indicated affine subspace take the polytope
$$
 \sum_{j\in B_i} y_j=l_i(x)\quad(1\le i\le5),\qquad y_j\ge0\quad(j\in\bigcup B_i),
 \qquad x\in\mathbb R^2.
$$
It is bounded since $x\in H$, and has dimension $2+n-5=d$ by the five independent equations and a strictly positive point. Each inequality cuts out a facet: one can set just that coordinate to zero, taking $x$ interior if its block is nonsingleton and in the relative interior of the corresponding side otherwise. At a vertex there is at most one positive coordinate in any block, since otherwise one could transfer mass either way. There are at most two completely zero blocks, since at most two sides of $H$ meet. Hence at most $n-3=d$ active inequalities at a vertex, so the polytope is simple. A set of coordinate facets meets if and only if all sides corresponding to the fully specified zero blocks meet: any residual sums can be assigned to unspecified coordinates. For a pentagon this fails exactly when the specified blocks include a disjoint pair of sides. Thus the dual simplicial polytope has boundary $\Delta$.

## 2. Computing the middle difference

The five forbidden sets have sizes $d-k+1,d-1,k,3,3$. In particular the last three are
$$
 C=F\cup\{c\},\qquad \{a,b,c\},\qquad \{a,b,t\}.
$$
For an indeterminate $z$, inclusion-exclusion on forbidden sets gives
$$
 h(\Delta,z)=(1-z)^{d-n}\sum_{\mathcal A}(-1)^{|\mathcal A|}
 z^{|\bigcup_{A\in\mathcal A} A|},
$$
where $\mathcal A$ ranges over subcollections of the five sets. Indeed substitute $z/(1-z)$ in the face enumerator by cardinality and multiply by $(1-z)^d$. Up to degree $k$, the sum is $1-z^k-2z^3+z^4$: the first two forbidden sets have size greater than $k$, a union of $C$ with either triple has size greater than $k$, and the two triples have union of size four. For $k=3$ the last displayed monomial contributes nothing. Therefore
$$
 g_k=[z^k] (1-z)h(\Delta,z)
     =(k+1)-1-2(k-2)+(k-3)=1.
$$

For the smallest instance $d=6,k=3$, take $t=1$, $T=\{2,3,4\}$, $F=\{5,6\}$, $c=7$, $\{a,b\}=\{8,9\}$. The facets are the complements in $[9]$ of precisely the triples
$$
 \{i,7,u\},\quad\{i,j,u\},\quad\{1,j,u\},\quad\{1,j,7\},\quad\{1,i,7\},
 \qquad i\in T,\quad j\in F,\quad u\in\{8,9\}.
$$
These are the five ways to omit a single letter from each block of a minimal vertex cover of the block pentagon. There are $6+12+4+2+3=27$ facets and $h=(1,3,6,7,6,3,1)$.

## 3. The obstruction

Assume the proposed complex exists, and denote the boundary of its exceptional $d$-cell by $E$. Thus $E$ is a simplicial homology $(d-1)$-sphere with all missing faces of dimension at most $d-k$. Its vertices are among those of $\Delta$, and every face of $E$ of size at most $k$ is in $\Delta$, since $k-1\le d-k$.

A simplicial homology $(d-1)$-sphere needs at least $d+1$ vertices, and on $d+1$ it is the boundary of a simplex: the facets adjacent to a fixed facet across its ridges are all forced. This has a missing face of dimension $d$, so $E$ has at least $d+2$ vertices.

On $d+2$ vertices the sphere is the join of two simplex boundaries. To see this, make a graph on its vertices with edges the complementary pairs of its facets. Each triple induces zero or two edges: its complement is either not a face or is a ridge in exactly two facets. Fixing one vertex, the even parity on triples shows that the edges are precisely the pairs across the partition into its neighbors and its nonneighbors (the vertex itself in the latter part). Thus the graph is complete bipartite, yielding the stated join by taking complements. The two parts are nonempty since there are facets, and neither is a singleton since every vertex belongs to some facet. Each part is a missing face, so for $E$ each has size at most $d-k+1$ and therefore at least $k+1$. In particular every subset of at most $k$ vertices of $E$ would be a face.

But any $d+2$ of our $d+3$ vertices contain at least one of the two **disjoint** missing faces $C$ and $\{a,b,t\}$ of $\Delta$, both of size at most $k$. This excludes the $d+2$ case. Hence the exceptional cell uses all $d+3$ vertices.

Every other cell is a simplex and all of its vertices are already in the exceptional cell. The common-face requirement forces its intersection with the exceptional cell to be the entire simplex, since no proper face of a simplex contains all its vertices. Thus all other cells are faces of the exceptional cell; in particular there is no other $d$-cell. The boundary complex must be $E=\Delta$. This is impossible because $T\cup F$ is a minimal nonface of $\Delta$ of dimension $d-2>d-k$.