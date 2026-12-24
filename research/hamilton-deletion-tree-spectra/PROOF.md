# Many spanning-tree counts after deleting a Hamilton cycle from a single host

**Scope.** The contribution is a quantitative improvement and a fixed-host restriction, not a new proof of an open order-of-growth conjecture.

Write $\tau(G)$ for the number of spanning trees of a finite simple graph $G$, and let $A_n$ be the set of positive such counts for $n$-vertex graphs. All logarithms are natural.

**Theorem.** For each fixed $\varepsilon>0$ and every sufficiently large $n$ there is an $n$-vertex simple graph $H$ such that
```math
 |\{\tau(H-E(C)): C\text{ a Hamilton cycle in }H\}|
 \ \ge\ \exp\bigl(\tfrac n3\log n-O_\varepsilon(n)\bigr).
```
The graphs counted in the lower bound have minimum degree at least $(1-\varepsilon)n$. There is also a balanced bipartite version with minimum degree at least $(1/2-\varepsilon)n$. For bipartite graphs of odd order, use parts of sizes $\lfloor n/2\rfloor,\lceil n/2\rceil$ and delete Hamilton paths with one fixed pair of endpoints instead of cycles. In each case all examples have the same degree at every labeled vertex.

In particular, $\log|A_n|\ge (n/3)\log n-O(n)$. The upper bound $\log |A_n|\le (n-2)\log n$ follows from Cayley's formula. Neither the sharp constant nor a long initial interval of counts is asserted.

## Context and idea

Sedláček defines the spectrum and asks for its dependence on $n$ in [*O kostrách konečných grafů* (1966), pp. 221–223](https://www.dml.cz/bitstream/handle/10338.dmlcz/108107/CasPestMat_091-1966-2_13.pdf#page=3); see also [his 1969 paper, pp. 217–218](https://dml.cz/bitstream/handle/10338.dmlcz/117654/CasPestMat_094-1969-2_10.pdf#page=2). Chan, Kontorovich and Pak formulated the $\exp(\Omega(n\log n))$ growth conjecture in [Conjecture 5.2](https://arxiv.org/pdf/2411.18782). [Jain, Theorem 1.1 (2026)](https://arxiv.org/pdf/2605.25088) already established this order with any fixed coefficient below $1/4$. We use his mechanism of encoding a word by consecutive continuants, recovering them from a pair of divisors of a tree number, and bounding the cost of factorization.

The change is to use three paths instead of two duplicated paths. Their two zero-sum directions see different boundary conditions from a fixed twist. This gives two independent linear combinations of the continuant pair. Permuting triples within six classes supplies the digits without variable anchor attachments. Only the three paths need vary. Fixed connectors then make their union part of a single Hamilton cycle.

## 1. Vertex sets and the fixed deletions

Choose an integer $t\ge1$ with $1/(6t)<\min(\varepsilon/2,1/16)$ and put
```math
 L=\left\lfloor\frac{n-60}{18t}\right\rfloor,\quad m=6tL,\quad r=n-3m.
```
Thus $60\le r<60+18t$, and we take $n$ large enough that $L\ge2$. Begin with $F=K_n$ or $F=K_{\lfloor n/2\rfloor,\lceil n/2\rceil}$. Use left and right sets of those sizes even in the complete case, as a convention for the construction.

There are $m$ main triples, each an ordered set of three distinct vertices. The slots $1,\ldots,m$ for them alternate left (odd) and right (even). Group slots by residue modulo 6, and in each residue partition the slots into $t$ groups of size $L$. Each group has its own fixed set of $L$ triples on the indicated side, with distinct ranks $1,\ldots,L$. Choose the particular triples occupying slots 1 and $m$ once and for all, and hold them fixed. The other triples of each group may be assigned to its slots by any bijection. There are
```math
 W=(L!)^{6t}/L^2
```
assignments, since the two end slots are in different groups.

There are also three fixed marker triples $a,b,c$ on the left, right, left respectively, and $r-9$ spare vertices, filling the two sides to their required sizes. All triples and spare vertices are disjoint. Our fixed deletions from $F$ are these:

1. Pair the groups in residue 1 with those in residue 4, those in 2 with those in 5, and those in 3 with those in 0, in each case by any fixed bijection. Between a pair of groups delete all nine edges between triples of ranks $u,v$ precisely when $u+v\le L+1$. Thus a rank-$u$ triple loses $3(L+1-u)$ neighbors per vertex. No pair of consecutive main slots is affected.
2. Write $U,V$ for the triples at slots 1 and $m$. On the four links $V a, a b, b c, c V$ delete perfect matchings of triples. Match equal coordinates on the first three links. On the closing link use the transposition $(12)$ on coordinates. The four links are all between opposite sides.
3. Let $D$ consist of the spare vertices and all vertices in $U,V,a,b,c$. Delete every edge of $F[D]$ having at least one spare endpoint.

Denote the resulting fixed graph by $B$. Given an assignment, let $P$ consist of the equal-coordinate matchings between each successive pair of main slots. Each such matching lies in $B$. Thus $P$ consists of three disjoint paths on $m$ vertices each, with respective ends $U_j,V_j$ for $1\le j\le3$. Put $G=B-E(P)$.

The maximum loss from the host degree is at most $3L+3+|D|$, where $3L\le n/(6t)$ and $|D|=O_t(1)$. This proves the stated minimum degree bounds. It also gives connectivity for all sufficiently large $n$: in the complete case the minimum degree is greater than $n/2$; in the bipartite case every two vertices on the same side have a common neighbor and no vertex is isolated. All degrees of $G$ are independent of the assignment, since each main vertex loses two path edges except those in $U,V$, which lose one.

## 2. A single host for Hamilton deletions

We give fixed connectors $Q$ made entirely of edges removed in step 3. In even order, $r=2p$, the vertices outside the main triples consist of $p$ on either side, including the markers. Make the transitions $V_1\to U_2$ and $V_2\to U_3$ through one fresh left spare and one fresh right spare, in that order, on each transition. Join $V_3$ to $U_1$ through the other $p-2$ left-right pairs of non-main vertices, in alternating order. To ensure every connector edge touches a spare, place the six left marker vertices in the left positions of pairs $2,4,6,8,10,12$ and the three right marker vertices in the right positions of pairs $14,16,18$. The other positions are occupied by spares. There is room since $p\ge30$. In particular all markers are separated, and both outer positions are spares.

For odd $n$ there is one extra right spare. First leave it out and form the same connectors. For the complete case, subdivide the edge between the two spares of the first transition by this extra spare. For the bipartite case, remove that same edge and attach the extra right spare to its left endpoint. This cuts the cycle and extends one end, leaving fixed endpoints on the right. These modifications still use only edges from step 3.

In every case $H=B+E(Q)$ is fixed. The union $P\cup Q$ is a Hamilton cycle (or the specified Hamilton path), since its three variable segments visit the main vertices exactly once and its connectors cover all other vertices. Removing its edges from $H$ leaves exactly $G$.

## 3. The two integer factors

Delete the row and column of a spare vertex from the Laplacian of $G$ to get $M$. The matrix-tree theorem gives $\det M=\tau(G)$. For each of
```math
 z_+=(1,1,-2)^\top,\qquad z_-=(1,-1,0)^\top
```
consider the space of vectors which vanish at spares and restrict on each main or marker triple to an arbitrary scalar multiple of that same $z_\sigma$. These spaces have dimension $m+3$. The transposition on the closing link has eigenvalue $\sigma=+1,-1$ respectively.

Both spaces are invariant. Indeed the Laplacian of $F$ acts as $n$ on a zero-sum vector supported on a triple in the complete case, or as the opposite part size in the bipartite case. Deleting a complete join between triples reduces only the diagonal in these coordinates, because each triple sums to zero. Step 3 acts likewise, since the spare neighbors removed are identical throughout each triple. Deleting an identity matching subtracts one from both endpoint diagonals and adds $+1$ in the linking entries. The transposed matching instead adds $\sigma$ there. The deleted spare coordinate receives zero in either case.

The two spaces are orthogonal. Their common orthogonal complement consists of vectors constant on each triple with arbitrary remaining spare entries. Since $M$ is symmetric, this complement is invariant too, and its restriction in the basis of triple indicators and spare unit vectors has integer entries: each image is an integer vector constant on triples, so its expansion just reads off those constants. Hence the product of the two restricted determinants divides $\tau(G)$ over the integers. No unimodularity of the combined basis is needed: this is a similarity over the reals with three integral blocks.

Let $x_i$ be the diagonal for main slot $i$ in either restricted matrix. Write $d_i=n$ in the complete case and the size of the opposite part in the bipartite case. If $u_i$ is the rank at slot $i$, then
```math
 x_i=d_i-3(L+1-u_i)-b_i-s_i,
```
where $b_1=1,\ b_i=2$ for $1<i<m$, and $b_m=3$ counts the path and marker matchings incident there. Here $s_i$ is the number of incident deletions per vertex in step 3, a known constant at the two ends and zero elsewhere. In particular $x_i\ge2$ for large $n$, and $x_i$ determines $u_i$.

Write $T$ for the tridiagonal matrix with diagonal $x_1,\ldots,x_m$ and off-diagonal entries $+1$. Let $K_i$ be its leading $i$-row principal determinant, $K_0=1,\ K_{-1}=0$. Both restricted matrices have form
```math
 \begin{pmatrix}T&e_m w_\sigma^\top\\ w_\sigma e_m^\top&J\end{pmatrix},
 \quad
 w_\sigma=(1,0,\sigma)^\top,\qquad
 J=\begin{pmatrix}h_a&1&0\\1&h_b&1\\0&1&h_c\end{pmatrix}.
```
The $h$'s are the corresponding host scalars minus 2 and the incident step-3 losses. They are fixed, independent of the assignment, and $J$ is positive definite for large $n$ by strict diagonal dominance. Set $D_0=\det J>0$ and $\beta_\sigma=w_\sigma^\top\operatorname{adj}(J)w_\sigma$. By taking the Schur complement of $J$ and expanding in the last diagonal of $T$, the two positive integer determinants are
```math
 F_\sigma=D_0K_m-\beta_\sigma K_{m-1}.
```
Positivity also follows from positive definiteness of the connected graph's Laplacian cofactor, since the restrictions have positive eigenvalues. Crucially $\operatorname{adj}(J)_{13}=1$, so $\beta_+-\beta_-=4$. Therefore the ordered pair $(F_+,F_-)$ recovers
```math
 K_{m-1}=(F_--F_+)/4,\qquad
 K_m=(F_++\beta_+K_{m-1})/D_0.
```

## 4. Decoding and counting

The recurrence $K_i=x_iK_{i-1}-K_{i-2}$ gives $0\le K_{i-2}<K_{i-1}$ by induction, since every $x_i\ge2$. Consequently
```math
 x_i=\left\lceil K_i/K_{i-1}\right\rceil,\qquad
 K_{i-2}=x_iK_{i-1}-K_i.
```
Working backwards recovers all ranks and hence the assignment, as each slot belongs to a known group with one triple per rank.

For any fixed count $N$, each of $F_+,F_-$ divides $N$, so there are at most $d(N)^2$ possible ordered pairs, where $d$ is the divisor function. Coprimality and unique factorization into the intended two factors are not assumed. Uniformly for $1\le N\le n^{n-2}$, $d(N)=\exp(O(n))$: primes up to $\sqrt n$ each contribute a factor at most $1+n\log_2 n$, and their total logarithmic contribution is $O(\sqrt n\log n)$. For larger primes the sum of exponents is at most $2\log N/\log n\le2n$, so the product of their factors is at most $2^{2n}$. Thus the number of distinct counts is at least $W\exp(-O(n))$. Finally
```math
 \log W=6t\log(L!)-2\log L=(n/3)\log n-O_\varepsilon(n)
```
by $L=n/(18t)+O_t(1)$. This proves the theorem.

## Reproducibility

Run `python3 check.py` from this directory. The check uses exact integer Laplacian cofactors and verifies that the host, vertex degrees, and (when present) Hamilton-path endpoints stay fixed as the assignments vary. It also checks divisibility and reconstructs the continuants. This finite check is supplementary; the counting argument above is symbolic.
