# A regular graph obstructing comparison along exact shortest paths

**Proposition.** There is an infinite, connected, simple, 79-regular graph with nonnegative Ollivier–Ricci curvature for its half-lazy walk in which both of the following fail uniformly over the root.

1. Relative volume doubling for sets containing every shortest path from the root to each of their vertices.
2. The hypothesis of the [bounded-flow criterion](../bounded-flow.md), even with arbitrary positive real weights bounded above and bounded away from zero.

This is a computer-assisted construction. The only computation in the proof is a finite verification of edge transport costs. The graph itself has volume doubling and pointwise diffusion. Its relevance is that regularity does not repair the proposed comparison along exact shortest paths.

## 1. Construction

Let $G$ be the [degree-four example](../trees/seam.md). Its vertices are

$$
\{(i,j)\in\mathbb Z^2:j\ge0,\ i\le j+2\}
\ \cup\ \{(i,-1):i\le0\}.
$$

Join nearest neighbors in the square grid and add the edge from $u=(0,-1)$ to $v=(1,0)$. Write $d_p$ for the degree at $p$ in $G$. This degree is three on the bottom row $j=-1$, two on the sloping boundary $i=j+2$, and four elsewhere.

Let $F=\mathbb F_2^6$, represented by the integers $0,\ldots,63$ with addition $\oplus$ given by bitwise exclusive-or. Define

$$
H=\{0,1,2,3,4,5,6,7\},\qquad S=\{0,1,2,4,8,16,32,56\}.
$$

For a base edge $pq$ let $C_{pq}=H$ in any of these cases.

- The edge is the diagonal $uv$.
- The edge joins rows $-1$ and $0$.
- The edge joins columns $0$ and $1$.

For all other edges put $C_{pq}=S$. For edges within a fiber use the following sets of shifts.

$$
\begin{aligned}
A_2&=\varnothing,\\
A_3&=\{15,21,26,28,31,37,39,55\},\\
A_4&=A_3\cup\{13,14,27,30,46,51,52,59\},\\
B_j&=F\setminus(\{0\}\cup A_j)\qquad(j=2,3,4).
\end{aligned}
$$

The graph $\widehat G$ has vertex set $V(G)\times F$. Each $(p,h)$ is joined to $(q,h\oplus c)$ for $q\sim p$ and $c\in C_{pq}$, and to $(p,h\oplus b)$ for $b\in B_{d_p}$. All shifts are involutions and the within-fiber shifts exclude zero. Thus the graph is undirected and simple. Every vertex has degree

$$
D=8d_p+|B_{d_p}|=79.
$$

Every fiber has diameter at most two internally, since its minimum internal degree is 47 on 64 vertices. As $0\in S\cap H$, paths can also be lifted keeping the label fixed. This proves connectedness. Projection to $G$ cannot increase distances, and the distance between $(p,0)$ and $(q,0)$ is exactly the base distance.

## 2. Curvature

For an edge $xy$ of a $D$-regular simple graph, let $U=N(x)\setminus\{y\}$ and $W=N(y)\setminus\{x\}$. A bijection $\sigma:U\to W$ with

$$
\sum_{a\in U}d(a,\sigma(a))\le D+1 \tag{1}
$$

suffices for nonnegative half-lazy curvature. Keep mass $1/(2D)$ at each endpoint, send $(D-1)/(2D)$ from $x$ to $y$, and use $\sigma$ for the other masses $1/(2D)$. The expected distance is at most one.

### Edges within a fiber

Suppose $x=(p,h)$ and $y=(p,h\oplus b)$.

- If $d_p=4$, translation by $b$ in every fiber is an automorphism carrying $x$ to $y$. It moves every vertex by one edge, since $B_4\subseteq B_3\subseteq B_2$. This gives the required coupling directly.
- If $d_p=2$, the fiber is a clique. Match its 62 common neighbors identically. Any remaining pair costs at most three via $xy$, so the total cost is at most $3(78-62)=48$.
- If $d_p=3$, there are at least $55+55-64=46$ common neighbors within the fiber. Match these identically. The base point $p$ has a neighbor $q$ of degree three to its left in the bottom row. Match the eight neighbors over $q$ by translation by $b$. Each pair costs one, since $b\in B_3$. The remaining cost is at most three per pair, giving a total at most $8+3(78-46-8)=80$.

### Edges between fibers

The accompanying [verification script](check_regular.py) checks (1). Here is the full reduction from infinitely many edges to the finite computation.

By translating the labels, take $x=(p,0)$, $y=(q,c)$ with $q\sim p$ and $c\in C_{pq}$. For $a\in U$, $b\in W$, their distance is zero if equal, one if adjacent, two if they have a common neighbor and neither earlier case applies, and three otherwise. The last bound follows from the path through $x,y$. The projections of $U,W$ and all intermediate vertices needed for those tests lie in the coordinate square of radius three around $p$. Each edge changes either coordinate by at most one, and any common neighbor of $a,b$ is within two steps of $x$.

Consequently it suffices to retain the occupied sites of that square, their base degrees, and the base edges inside the square with their shift sets, all recorded relative to $p$. For $p=(i,j)$ the following replacement leaves these data unchanged.

$$
p'=\begin{cases}
(-4,\min\{j,11\}) & i<-4,\\
(i,\min\{j,11\}) & -4\le i\le6,\\
(6,\min\{j-i+6,11\}) & i>6.
\end{cases}
$$

Indeed, for $i<-4$ the entire square stays strictly left of column zero even after the replacement. Its occupancy and degrees only see the lower boundary. For $i\le6$ and $j>11$, the replacement $j=11$ keeps all rows positive and $j+2-i>6$, so the sloping boundary is absent throughout the square. For $i>6$, first translate by $(6-i,6-i)$, preserving the sloping boundary. The translated center has second coordinate at least four, since $j\ge i-2$. The new square stays strictly above row zero and strictly to the right of column one, as did the old square. Clipping the new second coordinate at 11 is now justified as before.

There are 127 occupied centers in the indicated rectangle. They give 54 distinct profiles, and testing all base neighbors and shifts gives 1,632 bijections. The largest total cost is 80. For reproduction, run the script with assertions enabled in Python 3 with NumPy and SciPy installed.

```sh
python3 check_regular.py
```

The assignment solver proposes a permutation. The script checks bijectivity and the cost bound in integer arithmetic for each proposed permutation. Optimality of the assignment is unnecessary.

## 3. Hereditary sets and the weight obstruction

Fix $L\ge12$ and root $\widehat G$ at $\widehat o=((-L,-1),0)$. Write $o=(-L,-1)$. Use the following base set from the degree-four example.

$$
A_L=\{(i,-1):-L\le i\le0\}
\ \cup\ \{(i,j)\in V(G): i\ge1,\ j\ge0,\ (i-1)+j\le L\}.
$$

Each shortest path from $o$ to a vertex $(i,j)$ of the second part uses the whole bottom segment from $o$ to $u$, the diagonal to $v$, and then only upward and rightward steps. Indeed the coordinate sum must increase by $L+1+i+j$, and only the diagonal can contribute two units in a step. Taking all upward steps before the rightward steps attains length $L+i+j$. Shortest paths to the first part stay in the bottom segment. Hence $A_L$ is hereditary.

In the regular graph take

$$
\widehat A_L=\{(p,h): p\in A_L,\ d_{\widehat G}(\widehat o,(p,h))=d_G(o,p)\}.
$$

Any shortest path to such a vertex projects to a base shortest path. Every prefix also preserves distances, proving that $\widehat A_L$ is hereditary. It contains at least one label at each base vertex. In fact all labels are present from the fifth step of the bottom segment onward. The low three bits require at most three shifts among $1,2,4$. The high three bits require at most two shifts among $8,16,32,56$, since $56=8\oplus16\oplus32$. All these shifts are in $S$, and every edge permits shift zero.

The ball of radius $L+1$ meets $\widehat A_L$ in at most $64(L+2)$ vertices. The ball of radius $2L+2$ contains it all. In the second part of $A_L$, level $t=(i-1)+j$ has $1+\lfloor(t+1)/2\rfloor$ points, so the latter ball meets $\widehat A_L$ in at least $(L+1)^2/4$ vertices. This disproves uniform relative doubling, for either counting or degree measure.

Now assign weights in $[1,M]$ to the internal outward edges of $\widehat A_L$. Suppose weighted outflow minus weighted inflow, denoted by $b$, is nonincreasing along outward edges. Since the graph is regular, dividing by degree makes no difference to this comparison.

Each transition between two consecutive full fibers on the bottom segment uses $64\cdot8=512$ outward edges. Summing $b$ over the full fibers at bottom steps $6,\ldots,L-6$ gives at most $512(M-1)$ by cancellation, since the incoming cut from step five and the outgoing cut to step $L-5$ both have 512 edges. Every vertex in these $L-11$ fibers is an ancestor of every vertex over $z_j=(1,j)$ for $0\le j\le L$. Indeed at least six further bottom steps remain, enough to adjust to any label. Therefore

$$
 b(z_j,h)\le \frac{8(M-1)}{L-11}.
$$

Let $a_j$ be the total weight entering the fiber over $z_j$. This comes from a single preceding base vertex, namely $u$ for $j=0$ and $z_{j-1}$ otherwise. Hence $512\le a_j\le512M$. For $0\le j<L$ the two child fibers lie over $z_{j+1}$ and $(2,j)$. Each is full. Summing the drift bound over the fiber gives

$$
a_{j+1}+512-a_j\le\frac{512(M-1)}{L-11}.
$$

After summing in $j$, the bounds on $a_0,a_L$ yield

$$
M\ge1+\frac{L(L-11)}{2L-11}.
$$

Thus no uniform cap exists. Rescaling gives the same conclusion for any fixed positive lower bound on the weights.

The base graph has uniform doubling by the [degree-four result](../trees/degree4.md). Since balls of $\widehat G$ project onto the entire corresponding base ball and every fiber contains 64 vertices, $\widehat G$ also doubles. The [pointwise diffusion argument](../pointwise-diffusion.md#5-pointwise-diffusion) now applies.

## 4. How much slack can shortest-path shadows need?

Fix $m\ge1$ and form the Cartesian power $\widehat G^{\square m}$. It is a simple graph of degree $79m$. The half-lazy kernel is the uniform mixture of the coordinate half-lazy kernels. At an edge, couple the differing coordinate by its transport coupling and use identical steps in every other coordinate. This proves nonnegative curvature.

For a root $x$, a set $T$ in a single sphere of radius $N$, and integers $r,K\ge0$, define

$$
\mathcal S_{r,K}(T)=\{y:d(x,y)=r,\ d(y,T)\le N-r+K\}.
$$

For a fixed $m$, the comparison $|T|\le C_m|\mathcal S_{r,K}(T)|$ at $r=\lfloor N/2\rfloor$ requires $K\ge\lceil m/2\rceil$. If the same slack $K$ is to work for every fixed ratio range $2\le N/r\le c_m$ with arbitrary finite $c_m$, then $K\ge m$ is necessary.

Root at $x=(\widehat o,\ldots,\widehat o)$. Take all products of second-part vertices with label zero and with every $t_\ell=(i_\ell-1)+j_\ell$ between $\lceil L/(8m)\rceil$ and $\lfloor L/(4m)\rfloor$. There are at least $c'_m L^{2m}$ such products for large $L$. Group them by the sum of the $t_\ell$ and take a largest class $T$. Then $|T|\ge c''_m L^{2m-1}$ and all these points have the same distance $N=m(L+1)+\sum_\ell t_\ell$.

Consider $y\in\mathcal S_{r,K}(T)$ and a closest target. If a coordinate of $y$ projects to a base vertex outside $A_L$, no base shortest path to the target in that coordinate passes through the projection. Such a coordinate costs at least one unit of excess length by integrality. This holds in the lift as well, since projection can only shorten paths and the target has label zero. The excess lengths add over coordinates. At most $K$ coordinates can therefore project outside $A_L$. A coordinate projecting to the second part of $A_L$ costs at least $L+1$ units of radius. It follows that at most

$$
k_*=K+\left\lfloor\frac{r}{L+1}\right\rfloor
$$

coordinates project outside the bottom segment.

For a fixed choice of $k\le k_*$ such coordinates, their base projections have $O_m(L^{2k})$ choices for $r\le N$. The remaining $m-k$ coordinates have $O_m(L)$ choices each, and labels cost at most $64^m$. If $k_*<m$, one remaining bottom coordinate is determined up to a constant by the radius equation after the other vertices are fixed. Indeed its distance differs from the base distance by at most two by the fiber diameter bound. This yields

$$
|\mathcal S_{r,K}(T)|=O_m(L^{m+k_*-1})=o(|T|).
$$

For $r=\lfloor N/2\rfloor$ we have $r/(L+1)\le m/2+1/8$, so $K<\lceil m/2\rceil$ implies $k_*<m$. For $r=\lfloor L/2\rfloor$, the ratio $N/r$ stays bounded in terms of $m$ and $k_*=K$. This proves both obstructions. They concern the proposed shadow comparison, independently of the actual volume doubling and diffusion estimates.
