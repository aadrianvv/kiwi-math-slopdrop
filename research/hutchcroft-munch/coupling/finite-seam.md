# A finite obstruction to the bounded-flow criterion

This is a finite truncation of the [staircase construction](../trees/seam.md). It disproves the hypothesis of the [bounded-flow criterion](../bounded-flow.md), including the relaxation to real edge weights. It does not disprove pointwise diffusion.

Let $L\ge12$ be an integer. In the square lattice take the induced graph on
$$
 V_L=\{(i,j)\in\mathbb Z^2:-L\le i,\ -1\le j\le L,\ i\le j+2\}
       \setminus\{(1,-1)\}.
$$
Add the edge $uv$ between $u=(0,-1)$ and $v=(1,0)$. The resulting simple graph $G_L$ has maximum degree four.

## Checking curvature on a fixed finite graph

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

The exact lower bounds and matching assignments from the [infinite example](../trees/seam.md) carry over. The root now has degree two and the final vertical vertex lies on the upper boundary. The intermediate stem vertices still have degree three, and $(1,j)$ still has degree four for $0\le j<L$. These are the only degree values used for the lower bound. The root drift increases and the terminal drift remains negative in the proposed assignments. Thus the optimal real cap is $1+3L/7$ and the optimal integer cap is $L+1$.

The ambient graphs are covered by the [degree-four argument](../trees/degree4.md).
