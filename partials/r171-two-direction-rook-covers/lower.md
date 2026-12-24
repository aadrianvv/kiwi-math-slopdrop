# A lower bound for two-direction rook covers of the cube

[Sawhney and Stoner, *Hypercube Packings and Coverings with Higher Dimensional Rooks*, Australasian Journal of Combinatorics 77 (2020), 9–34, Question 5.2, p. 30](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p009.pdf#page=22) ask for the exact value of $a_{3,2}$. Their [Theorem 3.8](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p009.pdf#page=13) gives the lower bound about $0.583567$, strengthening their [2018 preprint, Theorem 14 and Question 23](https://arxiv.org/abs/1801.10607).

**Proposed bound.** For every $n\ge1$, covering $[n]^3$ requires at least $3n^2/5$ two-direction rooks. In particular $a_{3,2}\ge3/5$.

**Proof.** Use three disjoint vertex parts, one for each coordinate, with each part a copy of $[n]$. Give each vertex mass $1/n$, so integration over all vertices uses total mass three. Represent a coordinate line by the edge joining its two fixed coordinate values. The graph $G$ of all lines used by the rooks meets every tripartite triangle, since a point corresponds to the three lines through it.

Each rook uses two lines, represented by two edges with a common endpoint. Assign each used edge to one rook using it, and direct it out of that rook's common endpoint. For a vertex $v$ write $x,y$ for the masses of its neighbors in the two opposite parts, and $a,b$ for its outgoing neighbor masses in the same parts. Put $z=\max(a,b)$ and $T=\int z$. Each rook with common endpoint $v$ accounts for at most one outgoing edge to each opposite part. Thus $T$ is at most the number of rooks divided by $n^2$. If $E$ denotes the number of edges divided by $n^2$, put
$$
 E=\tfrac12\int(x+y)=\int(a+b),\qquad
 S=2T-E\ge\int\big[(z-x)_++(z-y)_+\big].
$$

For each $v$, the two sets of its nonneighbors in the opposite parts span a complete bipartite graph in $G$, since every tripartite triangle is met. Directing its edges charges them to those nonneighbors, with at most mass $z(w)$ charged at each vertex $w$ per unit of vertex mass. Hence
$$
 (1-x)(1-y)\le \int_{w\text{ in an opposite part},\ vw\notin G}z(w)\,dw.
$$
Integrating over $v$ gives $3-2E+\int xy\le2T-\int z(x+y)$. Equivalently,
$$
 6T\ge3+\int[xy+z(x+y)]+2S.                                           \tag{1}
$$

For $0\le x,y,z\le1$,
$$
 xy+(z-1/3)(x+y)-4z/3+1/3+
 \tfrac43\big[(z-x)_++(z-y)_+\big]\ge0.                               \tag{2}
$$
Indeed, for fixed $z$ the expression is affine separately in $x,y$ between successive breakpoints $0,z,1$. At $(x,y)=(0,0),(0,z),(0,1),(z,z),(z,1),(1,1)$ its values are respectively
$$
 \frac{4z+1}3,\quad z^2-\frac z3+\frac13,\quad z,\quad
 3(z-1/3)^2,\quad z^2+\frac z3,\quad \frac{2+2z}3,
$$
all nonnegative, and symmetry gives the remaining cases. Integrating (2) yields
$$
 \int[xy+z(x+y)]\ge \tfrac23 E+\tfrac43 T-1-\tfrac43 S
 =\tfrac83 T-1-2S.
$$
Substitution in (1) gives $T\ge3/5$. $\square$
