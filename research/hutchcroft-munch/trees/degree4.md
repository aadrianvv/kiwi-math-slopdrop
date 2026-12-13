# Uniform volume doubling in maximum degree four

Let the graph be simple and connected with maximum degree at most four, with nonnegative Ollivier–Ricci curvature for lazy simple random walk. The graph may be finite or infinite. We prove that it satisfies uniform volume doubling. No bipartiteness or regularity is assumed.

Write $d_v$ for degree, $L=P-I$ for the nonlazy walk generator, $Q=(I+P)/2$ for the lazy kernel. If $f$ is 1-Lipschitz and $f(v)=f(u)+1$ along an edge, then $Lf(v)\le Lf(u)$ by lazy contraction. Moreover when equality holds, every optimal coupling of $Q(u,\cdot),Q(v,\cdot)$ transports only from $y$ to $z$ with
$$
 f(z)-f(y)=d(y,z).
$$
Indeed, the average of the left side equals 1, and the expected distance is at most 1. This applies simultaneously to every such function with equality. We call such transport calibrated by $f$.

## Cones and light vertices

Fix nonempty $A\subset S(x,r)$, and set $F=d_x$, $G=r-d_A$, $\alpha=LF$, $\beta=LG$. We have $F\ge G$. For now impose the hypothesis $\beta(x)\le0$. The cone $H=\{F=G\}$ consists of the geodesics from $x$ to $A$. Its levels $H_i$ are indexed by $F=i$. We only direct edges between successive levels, outward. Write $p$ and $c$ for the numbers of parents and children. All neighbors of smaller $F$ are parents, and all neighbors of larger $G$ are children. On directed edges both $\alpha$ and $\beta$ are nonincreasing. Throughout $H$ we have $\alpha\ge\beta$ and $\beta\le0$, hence $c\le2$. A vertex reaches a target if there is a directed path to it.

We record the following simple observations.

* At a vertex $v$ with $\beta(v)<0$, at most one target is reached. Indeed the number of $G$-increasing neighbors is at most one, and this holds on every subsequent $G$-increasing step. This argument also applies off the cone to targets at distance $d_A(v)$.
* Write $G_b=r-d_b$ for a single target $b\in A$. At a vertex reaching many targets, at most $3^4=81$ of them have $LG_b(v)<0$. To see this, group by the increments of $G_b$ on the neighbors. Each group has the same local values as its maximum function, and negative Laplacian forces a singleton by the preceding argument. This reasoning applies at any vertex to targets attaining $G$. On the cone, each reached target has $LG_b(v)\le\beta(v)\le0$. Equality to zero forces $G_b=G$ on the entire neighborhood since $G_b\le G$ everywhere and equality holds at $v$.
* A vertex with $c=2$ necessarily has degree four and its two other neighbors have strictly smaller $G$. A vertex with $\beta=0$ and at least two parents has $p=c=2$, since parents have strictly smaller $G$.

Call a positive-level vertex light if $\alpha>0$. It has exactly one parent, and occurs in one of just three types. The values $\alpha=1/2,1/3,1/4$ correspond respectively to degree four with three $F$-increasing neighbors, degree three with two, and degree four with two plus one $F$-lateral neighbor. All positive-level ancestors of a light vertex are light.

There are at most 36 leaves of the light forest in $H$. Indeed, suppose $u\to v$ has $\alpha(u)=\alpha(v)>0$. We show $v$ has at most one light child. Use transport calibrated by $F$. When $\alpha$ is $1/2$ or $1/3$, every $F$-increasing neighbor of $u$ other than $v$ must send its mass to $F$-increasing neighbors of $v$ by adjacency. Each such image has at least two neighbors of smaller $F$, and so cannot be light. Equal degrees on the edge give the claim by counting mass. When $\alpha=1/4$, if both $F$-increasing neighbors of $v$ are light, then the other $F$-increasing neighbor of $u$ must coincide with the $F$-lateral neighbor of $v$ and fill all its mass. The $F$-lateral neighbor of $u$ then has no destination. It cannot reach $v$ at distance one because $v$ has a unique parent, nor either light child of $v$ at distance two because each has $v$ as unique parent. It cannot move to $u$ at zero cost. This proves the claim.

Thus branching can occur only at the first positive level or immediately after a strict decrease among the three positive values. There are at most two vertices at level one since $c(x)\le2$. Each vertex has at most two children, and a light path can encounter at most two strict decreases. Consequently there are at most $2\cdot2\cdot2^2=16$ leaves, and the more generous bound 36 suffices.

Let $e_i$ be the number of directed edges between $H_i$ and $H_{i+1}$. A positive term in
$$
 e_i-e_{i-1}=\sum_{v\in H_i}(c(v)-p(v)),\qquad 1\le i<r,
$$
requires $c=2,p=1$, and is at most one. In that case $v$ is light since it has at least two $F$-increasing neighbors. Hence for $n=|A|$ we have $n\le e_{r-1}\le36r$.

## A long row gives many vertices

Suppose $V_1,\ldots,V_L$ is a directed path in such a cone, with each $V_i$ having $p=1,c=2$. Assume a fixed set of $K$ targets is reached by every vertex. Assume $K\ge1000$ and $L\ge20$. Then in the levels occupied by this path there are at least
$$
 \frac{L}{2}\bigl(1+\min\{\lfloor L/8\rfloor,\lfloor K/400\rfloor\}\bigr) \tag{1}
$$
vertices of the cone.

For each integer $\lceil L/2\rceil\le t\le L$ truncate the path after $V_t$. Set $h=\min\{\lfloor L/8\rfloor,\lfloor K/400\rfloor\}$. Construct rows $R_{i,j}$ indexed by $0\le j\le h$ and $1+j\le i\le t-j$, where $R_{i,0}=V_i$. The level of $R_{i,j}$ equals that of $V_{i+j}$. In each row consecutive vertices are adjacent, all vertices have $c=2$, and a common family of at least $K-81(j+1)$ targets has $G_b=G$ on every row vertex and its neighbors. Indeed at the last vertex of the initial row discard the at most 81 exceptions with $LG_b<0$. Equality then holds along the row by monotonicity of $LG_b$ and $LG_b\le\beta\le0$ on this path.

To construct the next row abbreviate $U_i=R_{i,j}$, $a=1+j$, $q=t-j$. For $a\le i<q$, let $C_i$ be the other child of $U_i$ besides $U_{i+1}$. It reaches every target retained for this row. For $a\le i\le q-2$ we have
$$
 C_i\not\sim U_{i+2},\qquad C_i\sim C_{i+1}. \tag{2}
$$
The nonadjacency holds on the initial row by unique parents. On subsequent rows the only two parents of $U_{i+2}$ are $U_{i+1}$ and $R_{i+2,j-1}$, distinct by construction. The vertex $C_i$ differs from $U_{i+1}$ by definition, and from $R_{i+2,j-1}$ because the preceding row's nonadjacency (2) gives $U_i\not\sim R_{i+2,j-1}$. Now apply transport calibrated by $G$ on $U_i\to U_{i+1}$. The vertex $C_i$ has the same $G$ as $U_{i+1}$ and cannot coincide with it. Its mass must therefore move by adjacency to a child of $U_{i+1}$. The nonadjacency leaves only $C_{i+1}$.

Set $R_{i,j+1}=C_i$ for $a+1\le i<q$. Each such vertex has the two distinct parents $U_i,C_{i-1}$. Since it reaches more than one target it has $\beta=0$ and $p=c=2$. At the last new vertex discard at most 81 targets as before. This completes the construction. In every positive row away from the first position the two parents are exactly the vertices with one or the other index diminished.

The final vertices $R_{t-j,j}$ of these rows are all distinct. If those in rows $j<k$ coincide, descend $j$ vertical parent edges of the former to arrive at the unique-parent vertex $V_{t-j}$. Viewed from the latter, each step diminishes one of the indices by one, so one is still in a positive row with two parents. There is no left boundary issue since the first index remains at least $t-2h>h+1$. This contradiction proves distinctness. Summing over $t$ gives (1).

## Choosing a common path

We prove for all sufficiently large $r$ that
$$
 |B(x,r/2)|\ge c_0 r\, |A| \tag{3}
$$
for an absolute $c_0>0$. The case $n<10^8$ follows by following one geodesic, so assume $n\ge10^8$. If $e_l\ge n/2$ for all $l\in[r/8,r/4]$ the result follows from $|H_l|\ge e_l/2$. Otherwise fix such an $l$ with $e_l<n/2$.

Some light vertex $v$ at a level $k>l$ with $c(v)=2$ and a light child reaches at least $n/144$ targets. Otherwise remove the targets reached by all such vertices. Their minimal members in the light forest form an antichain of size at most 36, so at most $n/4$ targets are removed. In the cone to the remaining targets, a positive contribution to an edge count difference at levels above $l$ can occur only at a leaf of the original light forest. Thus $3n/4\le e_l+36<n/2+36$, a contradiction.

Take the light path $v_1,\ldots,v_k=v,v_{k+1}$ along the unique ancestors of $v$ and then to a light child. Discard at most 81 targets at $v$ with $LG_b(v)<0$. The rest also pass through $v_{k+1}$ in the sense that this child reaches all of them. Discard the at most 81 further exceptions at that child. The retained set $B$ has $|B|\ge n/300$. On the path, every such $G_b$ agrees with $G$ on all vertex neighborhoods and $\beta=LG_b=0$. This follows by backing up along the path as in the counting lemma. In particular every path vertex has $c=1$ or $2$.

## A change from one child to two

Consider an index $2\le i\le k-1$ with $c(u)=1,c(v)=2$ for $u=v_i$, $v=v_{i+1}$, and write $z=v_{i+2}$. The following observations will track transport outside the cone.

For light path vertices of degree three or four with $c=1$, exactly one neighbor decreases $G$, namely the parent, and the others besides the child are $G$-lateral. Since $\alpha>0$, there is at most one $F$-lateral neighbor. Any such neighbor is in the cone. Every off-cone neighbor therefore has $F-G=1$, and at least one exists. At a light vertex with $c=2$ exactly one neighbor is off the cone, namely the other $G$-decreasing neighbor besides the parent. Its excess $F-G$ equals 1 or 2, depending on whether $\alpha=1/4$ or $1/2$.

Along any transport calibrated by $G$, excess $F-G$ cannot increase. Hence $v$ has $\alpha(v)=1/4$. Its unique off-cone neighbor $w$ has $(F,G)=(i+1,i)$. The transport on $u\to v$ must supply $w$ from an off-cone neighbor of $u$ with the same $G$, so $w$ is itself adjacent to $u$. The transport on $v_{i-1}\to u$ must supply $w$ from lower $G$, since $w$ is at $F$-distance two from $v_{i-1}$ and cannot itself be a source there. Thus $w$ has a neighbor of $G$-value $i-1$.

The vertex $z$ has $\alpha(z)=1/4$ by monotonicity and positivity. Its unique off-cone neighbor has excess one and $F$ at least $i+2$. The transport on $v\to z$ must supply it from $w$, with both $F$ and $G$ increasing by one at every step of a joining geodesic. Therefore $w$ also has a neighbor $a_i$ with $(F,G)=(i+2,i+1)$. Its four neighbors are now accounted for, namely $u,v,a_i$ and its previously found $G$-decreasing neighbor. In particular $\beta(w)=1/4$. Each $b\in B$ attains $G$ at $a_i$, since it attains $G$ at the off-cone neighbor of $z$ and the joining geodesic is $G$-increasing.

We claim that $\alpha(u)>1/4$. If $\alpha(u)=1/4$, it has an $F$-lateral neighbor $t$ in the cone. The transport on $u\to v$ is simultaneously calibrated by $F$ and $G$. The mass of $t$ cannot move to $v$ since $v$ has unique parent $u$. It must move distance two to a child of $v$ along a path in the cone. It cannot move to $z$ because that child has unique parent $v$. Thus the other child $z'$ has a second parent $s$ in the cone. All targets of $B$ are reached by $z'$, so $z'$ has $p=c=2$. The transport on $v\to z'$ calibrated by $G$ must supply $s$ from a $G$-decreasing neighbor of $v$ by adjacency. This cannot be $u$ since $u$ has unique child $v$. Thus $s$ is adjacent to $w$. But $G(s)=i+1,F(s)=i+1$, whereas the only two $G$-increasing neighbors of $w$ are $v$ and $a_i$. Neither can be $s$. This proves the claim.

It follows that there can be at most one change from one child to two among the indices $2,\ldots,k-1$, because $\alpha$ cannot increase.

## A parallel row before the change

Suppose $c(v_j)=1$ on a consecutive stretch $s\le j\le i$ preceding such a change, with $s\ge2$ and $i-s\ge3$. Then $\alpha(v_j)>1/4$ throughout. Starting from $w_i=w$, trace off-cone neighbors $w_j$ of $v_j$ backward through this stretch. Every off-cone neighbor has $(F,G)=(j+1,j)$. By transport calibrated by $G$ on $v_j\to v_{j+1}$, the off-cone neighbor $w_{j+1}$ must receive mass from such a $w_j$ by adjacency. Hence $w_s,\ldots,w_i$ is a $G$-increasing path and $\beta(w_j)\ge1/4$.

For $s<j<i$ the vertex $w_j$ already has one $G$-decreasing neighbor $w_{j-1}$, a lateral neighbor $v_j$, and an increasing neighbor $w_{j+1}$. Its positive Laplacian forces degree four with another increasing neighbor $a_j$. We have $\beta(w_j)=1/4$ throughout $s<j\le i$. For $s<j<i$ the transport on $w_j\to w_{j+1}$ calibrated by $G$ forces
$$
 a_j\sim a_{j+1}.
$$
Indeed $a_j$ cannot coincide with the lateral neighbor $v_{j+1}$ since that vertex has only the $G$-decreasing neighbor $v_j$. Its mass must go to a $G$-increasing neighbor of $w_{j+1}$. For $j<i-1$ it cannot go to $w_{j+2}$ since that vertex has only the $G$-decreasing neighbor $w_{j+1}$. For $j=i-1$ it cannot go to $v=v_{i+1}$ since the only $G$-decreasing neighbors there are $u,w_i$, both distinct from $a_{i-1}$. This proves the adjacency.

Every $b\in B$ attains $G$ on this new path by backing up from $a_i$. Each $a_j$, $s+2\le j\le i$, has two $G$-decreasing neighbors $w_j,a_{j-1}$. They are distinct since $a_{j-1}$ was chosen as the alternative to $w_j$. Accordingly $\beta(a_j)\le0$ and the large common family forces $\beta(a_j)=0$ and exactly two increasing neighbors.

Re-root at $x'=a_{s+2}$ and use the target set $B$ at its common distance $r-G(x')$. The initial Laplacian bound still holds for the new distance potential, since the maximum over $B$ is bounded above by $G$ up to the additive normalization and agrees at $x'$. For $j\ge s+3$ the new path vertex $a_j$ has just one cone parent. Indeed, the alternative $w_j$ cannot be reached by a $G$-increasing path from $x'$ since its chain of unique $G$-decreasing neighbors goes back to $w_{s+3}\ne a_{s+2}$. Each such $a_j$ has two children in the new cone as well, because it still reaches all of $B$ and therefore the new potential has Laplacian zero and agrees with $G$ on its neighborhood up to normalization. Thus the counting lemma applies to any long initial portion of this path after $x'$.

## Finishing the comparison

On indices $2,\ldots,\lfloor r/8\rfloor$ there are at most four runs of constant $c$ by the switch restriction. Some run has length at least $r/40$. For a run with $c=2$, apply (1) directly. For a run with $c=1$, extend it to its next change to two children, which exists because $c(v_k)=2$. Use the parallel row construction on the extended run and apply (1) to the portion corresponding to the original run, omitting the first three indices. In either case $L\ge r/50$, $K\ge n/300$, and all the counted vertices are within $r/2$ of $x$. In the second case this follows by $d(x,a_{s+2})\le s+4$ and the levels counted from there. Since $n\le36r$, (1) now gives (3).

## Removing the initial Laplacian hypothesis

The following absolute growth argument uses the sphere-distance induction of Ding–Liu–Zhou, arXiv:2612.15157. For $A\subseteq S(x,r)$ nonempty, define $h_x(A)=1-Ld_A(x)$. If $h_x(A)\le j/4$ then $|A|\le\binom{r+j-1}{j-1}$ for $1\le j\le8$. For $r=0$ this is immediate. Otherwise select a neighbor $y$ toward $A$ and split into targets reachable via $y$ and the remainder. The former have radius $r-1$ at $y$ with no increase of $h$, since $Ld_A(y)\ge Ld_A(x)$ and restricting at a point of equality only raises the distance Laplacian. For the latter at $x$ the parameter $h$ decreases by at least $1/4$, since the distance at $y$ increases by at least one. Induct on $r+j$ and use Pascal's identity, with empty remainder for $j=1$. In particular $|S(x,r)|\le\binom{r+7}{7}$.

Fix an absolute $M$ so that $(3/2)^M>4\binom{M+7}{7}$. For any $y$ farther than $M$ from $x$, some vertex $z$ within distance $M$ on some geodesic to $y$ has $Ld_y(z)\ge0$. Otherwise throughout the first $M$ positive levels of the cone to $y$, the child count exceeds the number of neighbors farther from $y$ and hence exceeds the parent count. Degree at most four then gives $c\ge3p/2$ throughout these levels. The number of edges from the last such level out is at least $(3/2)^M$, contradicting the absolute sphere bound.

For fixed radius $r$ assign each target $y\in S(x,r)$ such a $z$ and group by $z$ and the increments of $d_y$ on its neighbors. Each group $A$ lies in $S(z,r-d(x,z))$ and has $Ld_A(z)\ge0$. There are at most $81|B(x,M)|$ groups, an absolute constant. By (3), for large enough $r$,
$$
 |S(x,r)|\le \frac C r |B(x,r/2+M)|.
$$
Sum over $R/2<r\le R$ to obtain $|B(x,R)|\le C' |B(x,R/2+M)|$. For sufficiently large $R$ this reduces the radius by a factor at least $4/3$. Three iterations, using the absolute growth estimate for all bounded radii, prove uniform volume doubling.

Degree and counting measure differ by at most a factor four. Apply [Section 5 of the triangle-free draft](../pointwise-diffusion.md) to conclude pointwise diffusion for both walks. That section uses only uniform doubling and the curvature assumption.
