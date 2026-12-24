# Allowing a fixed additive distance error does not repair relative doubling

Fix a nonnegative integer $s$. For a graph with a starting vertex $o$ and a target $a$, set
$$
 I_s(o,a)=\{z:d(o,z)+d(z,a)\le d(o,a)+s\}.
$$
For each $s$ there are finite connected **simple** graphs, of maximum degree bounded in terms of $s$ and with nonnegative half-lazy Ollivier–Ricci curvature, on which $I_s(o,a)$ fails to double uniformly about $o$. Even replacing the numerator by the exact interval $I_0(o,a)$ does not give a uniform comparison
$$
 |I_0(o,a)\cap B(o,2r)|\le C |I_s(o,a)\cap B(o,r)|
$$
with $C$ depending only on the degree bound and $s$.

## A simple graph for a product walk

Let $G$ be a finite connected simple graph of positive degrees $d_x\le4$. Suppose **nonlazy** one-step laws at adjacent vertices have Wasserstein distance at most one. For an integer $k\ge1$, form a graph on
$$
 V(G)^k\times (\mathbb Z/12\mathbb Z)^k.
$$
Write a vertex as $(x,g)$, with position $x$ and auxiliary labels $g$. For $d\in\{1,2,3,4\}$, let $H_d$ be the subgroup of order $d$ in $\mathbb Z/12\mathbb Z$. Join $(x,g)$ to $(y,h)$ when $x,y$ differ by a single graph edge in one coordinate $i$ and
$$
 h_j-g_j\in H_{d_{x_j}}\qquad (j\ne i).
$$
There is no restriction on the change of label in coordinate $i$. This is an undirected simple graph. From $(x,g)$ there are $12\prod_j d_{x_j}$ neighbors for each choice of $i$, and these families are disjoint. The maximum degree is at most $12k4^k$. One may keep all labels fixed along any position path. One may also alter an individual label at fixed position by stepping along an edge in its coordinate and immediately back. This proves connectedness.

A nonlazy step picks $i$ uniformly, picks a uniform neighbor of $x_i$, resamples $g_i$ uniformly, and independently adds a uniform element of $H_{d_{x_j}}$ to each $g_j$, $j\ne i$. All these choices, given $i$, are independent.

Consider adjacent starts differing in position coordinate $i$. Couple the choice of updated coordinate identically.
* If the chosen coordinate is $i$, couple the two nonlazy position moves in $G$ at expected distance at most one. The final labels can be coupled to agree in every coordinate, since the initial labels in each $j\ne i$ are in the same coset of $H_{d_{x_j}}$. The final graph distance is the distance of the two new positions in that coordinate, since labels may stay fixed along a shortest path.
* If the chosen coordinate is $l\ne i$, use the same position move and the same new label there. At each $j\notin\{i,l\}$ the two updated labels can again be identical. In coordinate $i$ use the prescribed laws separately. The resulting vertices are adjacent because the positions still differ in coordinate $i$ and all labels outside $i$ agree.

The expected distance is at most one. The half-lazy result follows by also coupling holding decisions identically. Projection never increases distance to the Cartesian product metric. Between any two vertices with all labels equal the distance is exactly the sum of the position distances.

## The base graphs

Use the [finite staircase graphs](finite-seam.md) $G_L$, $L\ge12$. They satisfy the stronger nonlazy hypothesis. The same local reduction to $G_{12}$ applies because it only concerns distances between neighborhoods. The [verification script](finite_seam.py) also computes the nonlazy assignment. For $m=\operatorname{lcm}(d_x,d_y)$ take $m/d_x$ copies of every neighbor of $x$ and the analogous list for $y$. The counts by $(m-\text{minimum cost},m)$ are

| Pair | Count |
|---|---:|
| $(0,3)$ | 47 |
| $(0,4)$ | 430 |
| $(0,6)$ | 5 |
| $(0,12)$ | 48 |
| $(1,4)$ | 1 |
| $(3,12)$ | 1 |

Every minimum cost is at most $m$. In particular this part also requires only integer arithmetic.

Set $k=2s+1$, take $L\ge 12k$ and let $p=(-L,-1)$, $m_L=\lfloor L/(3k)\rfloor$ and $q=(m_L,2m_L)$. Every shortest path from $p$ to $q$ traverses the bottom row to $(0,-1)$ and the added diagonal, as established for the finite staircase. In particular
$$
 |I_0(p,q)\cap B(p,L)|=L+1.
$$
On the other hand $I_0(p,q)$ contains the rectangle $1\le i\le m_L$,  $m_L\le j\le2m_L$. After crossing the diagonal one may go up then right to $(i,j)$, then up then right to $q$. All these paths are shortest, of length $L+3m_L\le L+L/k$.

## Failure on the product

Take the graph above with $k=2s+1$ factors based on $G_L$. Set $r=(s+1)L$. Let $o$ have every position equal to $p$, and $a$ every position equal to $q$, with all labels zero at both endpoints. For any $(x,g)\in I_s(o,a)$, projection and the exact distance between the endpoints give
$$
 \sum_{i=1}^k\left(d_G(p,x_i)+d_G(x_i,q)-d_G(p,q)\right)\le s.
$$
Each summand is a nonnegative integer. At least $k-s=s+1$ coordinates therefore lie on exact shortest paths. Inside $B(o,r)$ the sum of the coordinate distances from $p$ is at most $(s+1)L$. At least one of the exact coordinates consequently has distance at most $L$ from $p$, leaving only $L+1$ possibilities for it. The other coordinates have at most $|V_L|=O(L^2)$ choices each, so
$$
 |I_s(o,a)\cap B(o,r)|\le k12^k (L+1)|V_L|^{k-1}=O_s(L^{2k-1}).
$$
The product of the rectangles above, with all labels zero, lies in the exact interval and in $B(o,2r)$, since $d(o,a)\le kL+L=2r$. Consequently
$$
 |I_0(o,a)\cap B(o,2r)|\ge m_L^{2k}=\Omega_s(L^{2k}).
$$
The quotient of these cardinalities is unbounded as $L$ tends to infinity, disproving the mixed estimate and hence doubling on $I_s(o,a)$.

Thus allowing a fixed absolute error, including one, does not restore doubling of all approximate intervals. This does not address allowances growing with the degree or radius, and it is not an obstruction to doubling on the ambient graph.

## Perturbing the radial function

The same construction applies to any real function $h$ with $|h-d(o,\cdot)|\le s/2$. Allow any orientation rule using only arrows $x\to y$ with $h(y)\ge h(x)+1$. Let $A$ be the set of vertices from which some directed path, possibly of length zero, reaches $I_0(o,a)$. It is hereditary for these arrows. If $z\in A$ and such a path leads to $y\in I_0(o,a)$, then
$$
 d(z,y)\le h(y)-h(z)\le d(o,y)-d(o,z)+s.
$$
Thus $d(o,z)+d(z,a)\le d(o,a)+s$, proving $I_0(o,a)\subseteq A\subseteq I_s(o,a)$. The same unbounded doubling ratio follows for $A$. Taking $s=2$ permits perturbations of up to one unit at each vertex.

## The ambient walks are diffusive

The examples above satisfy the original pointwise estimate uniformly in $L$ for each fixed $k$. Indeed, let $X_n$ be the nonlazy walk on the lifted product and $x^i_n$ its position in factor $i$. Given the choices of updated coordinates, this projection has the one-time distribution of the ordinary walk on $G_L$ after $n_i$ updates, where $\sum_i n_i=n$. The [degree-four argument](../trees/degree4.md) bounds its mean squared displacement by $C n_i$ uniformly in $L$. The graph distance between the endpoints is at most
$$
 2k+\sum_{i=1}^k d_G(x^i_0,x^i_n)
$$
by moving the positions and then resetting the labels. Squaring, using Cauchy–Schwarz and taking expectations gives a bound of $8k^2+2kCn$ for $n\ge1$. Conditioning on the number of moves gives the half-lazy version. Thus the failure of the interval comparison can coexist with pointwise diffusion.
