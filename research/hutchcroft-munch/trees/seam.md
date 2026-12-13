# A degree-four obstruction to uniform edge weights

The hypothesis of the [bounded-flow criterion](../bounded-flow.md) fails on a single infinite graph of maximum degree four with just one triangle. Even positive **real** edge weights bounded above and below by degree-dependent constants cannot satisfy its monotonicity requirement. There is also a [finite family](../coupling/finite-seam.md). The counterexample concerns the auxiliary condition. The graph itself has volume doubling and pointwise diffusion by [the degree-four argument](degree4.md).

## The graph

Use the following subset of the square grid:
$$
V=\{(i,j)\in\mathbb Z^2:j\ge0,\ i\le j+2\}
  \ \cup\ \{(i,-1):i\le0\}.
$$
Include every nearest-neighbor grid edge with both endpoints in $V$, and add the single diagonal
$$
 u=(0,-1)\ \longleftrightarrow\ v=(1,0).
$$
The only triangle has third vertex $w=(0,0)$. Every vertex of the bottom row $j=-1$ has degree three. Every vertex on the sloping boundary $i=j+2$, $j\ge0$, has degree two. All others have degree four.

## Nonnegative Ollivier–Ricci curvature

Fix adjacent $x,y$ of degrees $a,b$. Write $U=N(x)\setminus\{y\}$ and $W=N(y)\setminus\{x\}$. In the coupling of the two half-lazy laws, first leave common mass at $x$ and $y$ in place. The residual mass is $1-1/(2a)-1/(2b)$. Routing it through $x\to y$, including the legs into $x$ from $U$ and out of $y$ to $W$, costs
$$
 1-\frac1{2a}-\frac1{2b}+\frac{a-1}{2a}+\frac{b-1}{2b}
 =2-\frac1a-\frac1b .
$$
For any disjointly allocated source and target masses between $U$ and $W$, routing a mass $m$ directly from $z$ to $z'$ saves $(3-d(z,z'))m$. All remaining mass can still use the original routing. Thus savings of $1-1/a-1/b$ suffice.

A grid square containing the edge gives a pair in $U,W$ at distance one. A common neighbor gives a pair at distance zero. Each pair can be assigned mass $1/(2\max(a,b))$ when distinct pairs use distinct sources and targets. The following cases cover every edge except the added diagonal.

| Degrees | Available pairs | Savings at least | Required |
|---|---|---:|---:|
| $4,4$ | Two perpendicular translates of the edge, with the exception described below | $1/2$ | $1/2$ |
| $3,3$ | One square above the bottom row | $1/3$ | $1/3$ |
| $2,4$ | One square on the interior side of the sloping boundary | $1/4$ | $1/4$ |
| $3,4$ | Two grid squares, with the exception described below | $1/2$ | $5/12$ |

On $wv$, the lower translate is replaced by the common neighbor $u$. On $uw$, the right translate is replaced by the common neighbor $v$. Both replacements improve the indicated savings. For the other degree-four edges, both perpendicular translates exist since each endpoint has its four grid neighbors, except that $v$ lacks its lower grid neighbor. The other degree-four edge at $v$ is vertical and needs only the left and right translates.

For the diagonal $u\to v$ of degrees $3,4$, match $1/8$ at the common neighbor $w$ to save $3/8$. The remaining source mass at $w$ is $1/6-1/8=1/24$. Send it to $(2,0)$, at distance two from $w$, to save another $1/24$. The total is $5/12$ as required. Thus every edge has half-lazy Wasserstein distance at most one.

## Hereditary sets with delayed growth

For each integer $L\ge1$ root the graph at $o=(-L,-1)$. Take the finite set
$$
 A_L=\{(i,-1):-L\le i\le0\}
 \ \cup\ \{(i,j)\in V:i\ge1,\ j\ge0,\ (i-1)+j\le L\}.
$$
The first part is a path of length $L$ ending at $u$. Every shortest path to a vertex of this path follows it, by the required increase of the first coordinate in each step.

For a vertex $(i,j)$ of the second part the distance from $o$ is $L+i+j$. Indeed the path along the bottom row to $u$, across the diagonal to $v$, then upward $j$ steps and rightward $i-1$ steps has this length. Each grid step increases the sum of the coordinates by at most one, and a shortest path can use the diagonal at most once. The coordinate sum must increase by $L+1+i+j$, so the stated path is shortest. Equality forces the forward diagonal and only upward or rightward grid steps. In particular every shortest path uses the entire initial path to $u$ and then stays in $A_L$. Thus $A_L$ is hereditary.

The second part starts at $v$, which has distance $L+1$ from the root. Its layer $t=(i-1)+j$ has cardinality
$$
 m_t=1+\left\lfloor\frac{t+1}{2}\right\rfloor,\qquad 0\le t\le L,
$$
by $i\le j+2$. Hence
$$
 |A_L\cap B(o,L+1)|=L+2,\qquad
 |A_L\cap B(o,2L+2)|\ge\sum_{t=0}^L m_t\ge (L+1)^2/4.
$$
This already disproves uniform relative doubling for all hereditary sets.

## Quantitative obstruction to edge weights

Orient the edges of $A_L$ that increase distance from $o$ by one. Suppose each such edge has a real weight in $[1,M]$ and
$$
 s(z)=\frac{\text{outgoing weight at }z-\text{incoming weight at }z}{d_z}
$$
is nonincreasing along these edges. Let $b_1,\ldots,b_{L+1}$ be the successive weights from $o$ to $v$, including the diagonal as the last edge. At the $L$ intermediate vertices the drifts are $(b_{h+1}-b_h)/3$. Every vertex $z$ in the second part descends from all of them. Consequently
$$
 s(z)\le\frac{b_{L+1}-b_1}{3L}\le\frac{M-1}{3L}.
$$

Now use the vertical path $z_j=(1,j)$ for $0\le j\le L$. Let $a_j$ be the weight entering $z_j$ on this path, with $a_0=b_{L+1}$. Each $z_j$ for $j<L$ has ambient degree four, exactly one parent in $A_L$ and two children in $A_L$, namely $z_{j+1}$ and $(2,j)$. Thus
$$
 a_{j+1}+1-a_j\le4s(z_j)\le\frac{4(M-1)}{3L}.
$$
Summing gives
$$
 1+L-M\le a_L+L-a_0\le\frac{4(M-1)}3,
 \qquad\text{hence}\qquad M\ge 1+\frac{3L}{7}.
$$
This diverges even though the graph is fixed. Any common positive lower bound instead of one is equivalent by scaling.

For integer weights, if $M\le L$ then a positive drift anywhere in the second part would force all $L$ intermediate differences $b_{h+1}-b_h$ to be at least one, which is impossible. Nonpositive drift throughout the second part gives $a_{j+1}+1\le a_j$, so $M\ge a_0\ge L+1$ after all. Therefore an integral assignment must have a weight of at least $L+1$.

Both lower bounds are attained. For real weights put $b_h=1+3(h-1)/7$ on the initial path, $a_j=1+3(L-j)/7$ along the vertical path, and one on all remaining edges. The two formulas agree on the diagonal. For integer weights put $b_h=L+1$ and $a_j=L+1-j$, again with all remaining weights one. In either assignment the intermediate vertices of the initial path and the nonterminal vertices of the vertical path share a common drift, respectively $1/7$ and zero. The root drift is larger. All other nonterminal vertices of the second part have drift zero, since vertices on the sloping boundary have one parent and one child and the other vertices have two of each. The final layer has negative drift. No edge points from a zero-drift vertex off the vertical path into that path. This verifies monotonicity on all outward edges.
