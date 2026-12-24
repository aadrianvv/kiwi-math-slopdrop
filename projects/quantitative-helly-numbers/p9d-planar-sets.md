# Finite planar Helly number implies sublinear quantitative Helly numbers

This answers Question 1 of Averkov, González Merino, Henze, Paschke and Weltge ([arXiv:1602.07839](https://arxiv.org/abs/1602.07839)) for every discrete subset of the plane. The following finite statement suffices.

**Proposition.** Fix $C<\infty$. Finite planar point sets $A$ with $n$ convex hull vertices and $|A|\le Cn$ contain empty convex polygons with arbitrarily many vertices as $n\to\infty$. Here empty means that the only points of $A$ in the closed polygon are its vertices.

**Proof.** Suppose towards contradiction there is a sequence with $n\to\infty$ and a fixed bound $h$ on the number of vertices of any empty polygon. Enumerate the vertices $v_i$ counterclockwise, with indices modulo $n$. We first choose a root and a sequence of future vertices to use as centers of projection.

### The projection count

For $1\le r<k<n$, consider
$$
 A_{i,k}=A\cap\operatorname{conv}(v_i,\ldots,v_{i+k-1}).
$$
Let $B_{i,k}(r)$ be the number of points of $A_{i,k}$ in the closed angular sector at $v_{i+k}$ spanned by $v_i$ and $v_{i+r}$. All these angles are inside the open half-plane containing the other vertices, bounded by a strict supporting line at $v_{i+k}$. When we send $v_{i+k}$ projectively to vertical infinity, the sector is the closed strip between the two corresponding vertical lines.

Fix $K\le n/3$ and sum over all roots $i$ and $2\le k\le K$, $k>r$. For each center $v_j=v_{i+k}$, all points counted belong to $A_{j-K,K}$. As $k$ varies with center fixed, the sectors are intervals of length $r$ in the strict angular ordering of the other vertices, each starting at a distinct vertex. A point belongs to at most $r+1$ such sectors, including ties on the boundary. Also
$$
 \sum_j |A_{j-K,K}|\le K |A|.
$$
Indeed, the caps from disjoint blocks of consecutive vertices are disjoint. Therefore for any fixed $p\in A$ all length-$K$ blocks whose caps contain $p$ intersect pairwise, so they contain a common index. To see this, fix one such block and unwrap all blocks meeting it on an interval of length $3K-2<n$. Pairwise intersecting intervals have a common point.

Use only $K\le n/3$. With the root $i$ uniform and
$$
 W_{i,k}=\sum_{1\le r<k}2^{-r}B_{i,k}(r),
$$
we obtain
$$
 \sum_{k=2}^K \mathbb E_i W_{i,k}
 \le CK\sum_{r\ge1}(r+1)2^{-r}=3CK.
$$
Call $k$ good at root $i$ if $W_{i,k}\le 12C$. Thus the expected number of good indices in $[2,K]$ is at least $K-1-K/4$.

### A limit of finite configurations

Pass to a subsequence so that the frequencies, over the choice of root, of each finite binary pattern of good indices $2,\ldots,K$ converge for every $K$. The limiting frequencies are consistent and define a probability law on infinite binary sequences, for instance by recursively partitioning the unit interval into intervals of these lengths. The expected fraction of good indices through $K$ under this law has liminf at least $3/4$. Consequently some sequence has infinitely many good indices and every one of its prefixes has positive limiting frequency. Indeed, otherwise the fraction would converge to zero almost surely and bounded convergence would contradict the expectation bound. The prefixes of probability zero constitute only a countable union of null events.

Write $k_1<k_2<\cdots$ for the good indices of this sequence. Choose members of the original sequence with roots realizing successively longer prefixes, and relabel the root as $0$. For fixed $k=k_t$, eventually
$$
 |A_{0,k}|=B_{0,k}(k-1)\le 12C\,2^{k-1}.
$$
Hence a diagonal subsequence stabilizes the finite order types of the nested sets $A_{0,k_t}$ with marked vertices $v_0,\ldots,v_{k_t-1}$, including all inclusions. To implement this, label new points of each successive difference in any order and stabilize each finite list of labels and all triple orientation signs, allowing zero signs. One may also record collinear betweenness.

Denote the abstract increasing union of these stabilized sets by $D$. Every finite configuration in $D$ is realized in an original point set with its prescribed orientation signs. In particular every sufficiently large stage containing a given finite subset records **all** points in its convex hull. This follows from the convexity of the stage's defining cap and the definition of $A_{0,k_t}$. There is no need to realize $D$ itself in the real plane.

### A locally finite order

Thin the sequence of centers $v_{k_t}$ once more so that for every distinct pair $p,q\in D$ the sign of
$$
 \operatorname{orient}(p,q,v_{k_t})
$$
is eventually constant. This is possible by countability. The eventual sign is nonzero, since three distinct convex hull vertices cannot be collinear. Declare $p<q$ precisely when it is positive.

On every finite subset this is the increasing horizontal order in an orientation-preserving projective chart sending a sufficiently late chosen center to upward vertical infinity. In detail, in a real realization take a strict supporting line at that center as the line at infinity, with the other marked vertices and all points in their convex hull on its positive side. Choose the horizontal direction so that positive orientation with the center last is increasing horizontal order. For example, use positively oriented affine coordinates with center $(0,0)$ and supporting line $y=0$, the points lying in $y>0$. The chart $(x,y)\mapsto(-x/y,1/y)$ preserves orientation, and the difference of the new horizontal coordinates of $q$ and $p$ has the sign of $x_p y_q-x_q y_p$. The order is therefore strict and transitive, and the marked vertices increase in index. Every point belongs to the convex hull of a finite prefix of vertices, so it lies between $v_0$ and some $v_r$ in this order.

Every order interval $[v_0,v_r]$ has at most $12C\,2^r$ points. Indeed, each finite subset of this interval lies in a fixed stage and eventually in the closed sector at each sufficiently late chosen center spanned by $v_0,v_r$. Apply the count $B_{0,k_t}(r)\le 12C\,2^r$ there. Thus every point has finitely many predecessors, and every pair $p<q$ has a later point $z>q$ with positive orientation $(p,q,z)$, by the very definition of the order.

### The empty polygon

Start with $p_0=v_0$ and its immediate successor $p_1$. Given $p_{j-1}<p_j$, let $p_{j+1}$ be the first point after $p_j$ giving strictly positive orientation $(p_{j-1},p_j,p_{j+1})$. Existence follows from the two preceding properties.

Any finite prefix is a strictly convex lower chain in a projective chart as above. Each skipped point between $p_j$ and $p_{j+1}$, for $j\ge1$, lies on or below the extension of the preceding edge by minimality. It is strictly below the new edge, whose slope is strictly larger. There are no skipped points on the first step. Points outside the horizontal range cannot belong to the polygon. To apply this argument in a real configuration, take a fixed stage containing the whole prefix, then use a sufficiently late center for which the horizontal order of **all points of that stage** has stabilized. Realize these data together in an original configuration. Every point of the original configuration in the convex hull of the prefix belongs to the fixed stage, and the projective chart preserves convex hulls there. Hence the prefix gives an empty polygon. Taking more than $h$ vertices yields a contradiction. $\square$

**Corollary.** For a discrete $S\subseteq\mathbb R^2$ with finite Helly number, $g(S,k)=o(k)$ and $c(S,k)=o(k)$, taking unattainable counts as zero for these asymptotic statements. Here $g$ maximizes the vertex count among polygons with vertices in $S$ and $k$ other $S$-points. The quantitative Helly number $c$ is the least number of sets always sufficient to retain exactly $k$ common $S$-points from a finite family of convex sets having exactly that many.

Indeed, otherwise for $g$ a sequence of polygons with $n\ge\epsilon k$ vertices and $k\to\infty$ other $S$-points would give the forbidden point sets by taking $A=S\cap P$. Empty polygons in $A$ are empty in $S$, so their vertex numbers are bounded by $h(S)=g(S,0)$. Each fixed $g(S,j)$ is finite when attainable by Averkov et al., Theorem 3 and (7). Their Theorem 2 bounds $c(S,k)$ by $\max_{0\le j\le k}g(S,j)$, which gives the claim.

**Related work.** [Valtr (2002), Theorem 6](https://doi.org/10.1007/s00454-002-2898-x) gives large empty polygons under a different hypothesis involving a partition into a fixed number of classes with bounded numbers of same-class points in triangles. Here only a positive proportion of hull vertices is assumed. The other points can be arbitrarily arranged.

**Scope.** This is an unrefereed proposal. The compactness argument gives no rate. A [finite alternative](supporting/geom26/effective.md) gives a computable threshold. Dimensions three and higher remain open. Searches on discrete quantitative Helly numbers and empty convex polygons, including arXiv, citation listings, Crossref and the two comparison repositories, did not identify this planar implication. Some services were rate-limited. No priority guarantee is implied.
