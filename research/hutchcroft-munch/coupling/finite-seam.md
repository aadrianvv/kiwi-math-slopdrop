# A finite obstruction to the bounded-flow criterion

This is a finite truncation of the staircase construction. It disproves the hypothesis of the [bounded-flow criterion](../bounded-flow.md), including the relaxation to real edge weights. It does not disprove pointwise diffusion.

Let $L\ge12$ be an integer. In the square lattice take the induced graph on
$$
 V_L=\{(i,j)\in\mathbb Z^2:-L\le i,\ -1\le j\le L,\ i\le j+2\}
       \setminus\{(1,-1)\}.
$$
Add the edge $uv$ between $u=(0,-1)$ and $v=(1,0)$. The resulting simple graph $G_L$ has maximum degree four.

## A direct coupling

The graph has nonnegative curvature even for the nonlazy walk. Fix an edge $xy$ with endpoint degrees $a\le b$. Couple the two uniform neighbor measures. Using one edge of transport, any remaining mass at $y$ on the first side can serve any neighbor of $y$ on the second, and any remaining mass at a neighbor of $x$ on the first side can go to $x$ on the second. Thus it suffices to match mass
$$
 M_0=\max\{0,1-1/a-1/b\}
$$
from $N(x)\setminus\{y\}$ to $N(y)\setminus\{x\}$ with average cost at most one. For $1/a+1/b>1$, send the additional mass $1/a+1/b-1$ directly from $y$ to $x$.

Each grid square through $xy$ supplies an adjacent pair of external neighbors and each common neighbor supplies a coincident pair. Distinct perpendicular translates of a grid edge use disjoint pairs, and the common neighbor in the triangle is distinct from the endpoints of the available translate. Each such pair can carry mass $1/b$. In particular two pairs suffice for degrees $(4,4)$ and $(3,4)$, one suffices for $(3,3),(2,3),(2,4)$, and no pairs are needed for smaller degree combinations.

Here is the geometry for every grid edge. The vertices of degree three lie on the bottom, left or top side, excluding the two left corners and the topmost vertex of the sloping boundary. The latter is a leaf. The two left corners and the other points on $i=j+2$ have degree two. All others have degree four.
* Two degree-four endpoints have both perpendicular translates unless the edge is incident to $v$, which lacks its lower grid neighbor. The vertical edge at $v$ still has both translates, while on the edge from $v$ to $(0,0)$ the common neighbor $u$ replaces the lower translate.
* Adjacent degree-three endpoints lie on the same straight side, giving the square on the inside. From a degree-three side vertex to an adjacent degree-four vertex the edge goes inward and has both translates, except on the edge $u$ to $(0,0)$, where the common neighbor $v$ replaces the right translate.
* At the two left corners the interior square is available. At a degree-two sloping-boundary vertex the two edges point west and north, so its northwest square serves both edges.

For the added diagonal from $u$ to $v$, the degrees are three and four. Write $w=(0,0)$. Match $1/4$ at $w$ to itself, $1/12$ from $w$ to $(2,0)$ at cost two, and $1/12$ from $(-1,-1)$ to $(1,1)$ at cost at most three. This is mass $5/12=M_0$ with total cost at most $5/12$. The coupling is complete. Coupling the holding decisions identically proves the half-lazy version.

## Independent finite check

The half-lazy walk has nonnegative Ollivier–Ricci curvature on every edge of every $G_L$. Here is a finite certificate procedure using just the Python standard library. The [verification script](finite_seam.py) runs on $G_{12}$. It checks all 532 edges, with 477 of them having zero curvature.

For an edge $xy$, take $m=\operatorname{lcm}(2d_x,2d_y)$, list $m/2$ copies of $x$ and $m/(2d_x)$ copies of each neighbor, and form the analogous list for $y$. Matching these two lists at total cost at most $m$ gives the desired coupling. Each cost is 0 for coincident entries, 1 for adjacent distinct entries, 2 for remaining pairs with a common neighbor, and 3 otherwise by the path through $x,y$. The script minimizes the sum by trying each available match for the next entry and memoizing the remaining multiplicities. The calculation uses integer arithmetic. The counts by $(m-\text{minimum cost},m)$ are

| Pair | Count |
|---|---:|
| $(0,6)$ | 46 |
| $(0,8)$ | 430 |
| $(0,24)$ | 1 |
| $(1,8)$ | 1 |
| $(2,6)$ | 1 |
| $(2,12)$ | 5 |
| $(2,24)$ | 47 |
| $(6,24)$ | 1 |

To see that this verifies every $L\ge12$, the cost matrix for an edge based at $(i,j)$ is determined by the translated graph within coordinate distance two in the maximum norm, including the direction of the second endpoint. Indeed every vertex used for a cost at most two is inside that box. Put
$$
 a=i+L,\qquad b=j+1,\qquad c=L-j,\qquad e=j+2-i.
$$
The values $a,b,c,e$ capped respectively at $4,4,4,7$ determine the box. They determine the four boundary constraints there. The deleted vertex and the two ends of the extra edge can only appear when $b<4$ and $e<7$, and in that case $i,j$ are determined exactly.

Every capped tuple occurring for $L\ge12$ also occurs for $12$. The identities $b+c=L+1$ and $a+e=L+1+b$ give an explicit choice. First choose $b',c'$ with sum $13$, preserving whichever of $b,c$ is below $4$. If neither is below $4$, use $b'=4,c'=9$. Next choose $a',e'$ with sum $13+b'$, preserving $a$ if $a<4$ or $e$ if $e<7$. Both cannot be small simultaneously. If neither is small use $a'=4$ and the remaining amount for $e'$. Then $i'=a'-12,j'=b'-1$ give the required vertex of $G_{12}$. Thus the transport calculation covers the whole family.

## Why the weights must grow

Root $G_L$ at $o=(-L,-1)$. Write
$$
 S=\{(i,-1):-L\le i\le 0\},\qquad
 C_t=\{(i,j)\in V_L:i\ge 1,\ j\ge0,\ (i-1)+j=t\}.
$$
The set $A_L=S\cup\bigcup_{t=0}^L C_t$ is hereditary. To see this, distance to a vertex of $C_t$ is $L+1+t$. The ordinary coordinate sum bound requires one more step without the added edge. A shortest path can use that edge only once and must use it in the forward direction. It must first follow the stem $S$ to $u$, then step to $v$ and follow increasing coordinate steps. Such a path exists by going north before east after the added edge. The stem itself has unique shortest paths along the bottom row. Thus all shortest paths to $A_L$ lie in $A_L$. The only edge from $S$ into the remainder of $A_L$ is $uv$.

Suppose internal outward edges have real weights in $[1,M]$, and their outgoing minus incoming weight at a vertex divided by its degree is nonincreasing along outward edges. Write this normalized divergence as $s$ and put $\pi(x)=d_x$. The following dual witness recovers the sharp bound from the [infinite staircase](../trees/seam.md). Set $h$ to $1/3$ at every vertex of $S$ except $o$, to $-1/4$ at $(1,j)$ for $0\le j<L$, and to zero elsewhere in $A_L$. Every one of those stem vertices precedes every one of those vertical vertices. They have ambient degrees three and four, respectively, and each group contains $L$ vertices. It follows that
$$
 0\le \sum_{x\in A_L}\pi(x)h(x)s(x)
   =\sum_{x\to y}w(x,y)(h(x)-h(y))
   \le \frac{7}{12}M-\frac13-\frac{L+1}4.
$$
Indeed, the only positive contribution on the right is from the added edge. The other nonzero terms come from the first stem edge, the $L$ edges from $(1,j)$ to $(2,j)$ for $0\le j<L$, and the edge from $(1,L-1)$ to $(1,L)$. Consequently $M\ge 1+3L/7$.

For integer weights, $M\ge L+1$. If $s(v)>0$, every stem vertex has positive integral unnormalized divergence. Summation gives $w(u,v)\ge L+1$. If $s(v)\le0$, every vertex of the vertical path $(1,j)$ has nonpositive divergence. Summing over the first $L$ of them gives $w(u,v)\ge L+1$ from the $L$ rightward edges and the last vertical edge. Both lower bounds are attained by the assignments in the infinite example. Truncation decreases the degree at $o$ and the top endpoint $(1,L)$, increasing the positive root drift and making the negative terminal drift more negative. All other relevant degrees agree with the infinite graph.

In fact $|A_L\cap B(o,L)|=L+1$ whereas $|A_L\cap B(o,2L)|\ge L^2/4$. Thus even relative doubling on every hereditary set fails. The ambient graphs are covered by the [degree-four argument](../trees/degree4.md).
