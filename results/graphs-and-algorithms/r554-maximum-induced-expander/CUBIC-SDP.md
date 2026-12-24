# A superpolynomial obstruction to rounding the maximum induced expander SDP, even on cubic graphs

Research manuscript. The target is **SDP 1** of [Oveis Gharan–Rezaei, *Approximation Algorithms for Finding Maximum Induced Expanders*, p. 5, (4)–(6)](https://arxiv.org/pdf/1511.02786#page=5). We use the output-size slack in their Theorem 1.4. This is an integrality-gap statement, **not** a computational hardness result for arbitrary algorithms or stronger relaxations.

## 1. Quantifiers and result

For a finite unweighted undirected graph $G=(V,E)$, $|V|=n$, write $L_{ij}=(e_i-e_j)(e_i-e_j)^*$, and $L_{G[B]}$ for the positive unnormalized Laplacian of the induced graph on $B$. Use increasing eigenvalue order. Put
$$
 \Lambda_s(G)=\max_{|B|\ge s}\lambda_2(L_{G[B]}),\qquad s=\delta n .
$$
In the construction $s$ is integral. As in SDP 1, maximize $\lambda$ over nonnegative $x_e$ on edges, not identically zero, and nonnegative symmetric $y_{ij}$ on vertex pairs, with
$$
 \begin{gathered}
 \sum_{e\in E}x_e L_e \succeq \lambda\sum_{i<j}y_{ij}L_{ij},\\
 p_i:=\sum_j y_{ij}\ \ge\ \max_{e\ni i}x_e,\qquad
 s y_{ij}\le p_i \quad\text{for all }i,j .
 \end{gathered}
 \tag{1}
$$
The unordered-pair convention matches the complete-graph identity following their (6). The proof also covers the literal ordered double sum on the right (a factor two), and covers either excluding the diagonal or allowing diagonal demands subject to the same spread constraint. Our feasible solution has zero diagonal; our upper bound permits such diagonal entries. Denote the supremal value by $\lambda_{\rm SDP}$.

**Theorem.** For every integer $k\ge16$ there is a connected simple unweighted $3$-regular graph $G_k$ with
$$
 H=2k^2+k,\qquad n=12\cdot 2^H-2,\qquad
 s=2^k-1,\qquad \delta=s/n,
$$
such that
$$
 \frac{1}{108 k^2}\le\lambda_{\rm SDP}\le\frac{4800}{k^2},\qquad
 \frac{1}{6s}\le\Lambda_s(G_k)
 \le \Lambda_{\lceil3s/8\rceil}(G_k)\le\frac{32}{s}.
 \tag{2}
$$
In particular the gap between the SDP value and the best induced gap even at the relaxed size is $\Theta(2^k/k^2)$. Here $\log(1/\delta)=2k^2\log2+O(1)$ and $\Delta/\lambda_{\rm SDP}=\Theta(k^2)$ with $\Delta=3$. Consequently no guarantee rounding **every feasible solution** of (1) to size at least $3\delta n/8$ can have loss bounded by any fixed polynomial in $\Delta/\lambda$ and $\log(1/\delta)$ together. Equivalently the gap on this family grows as $\exp(\Theta(\sqrt{\Delta/\lambda_{\rm SDP}}))$ and as $\exp(\Theta(\sqrt{\log(1/\delta)}))$.

This rules out the polynomial replacement suggested in [§6](https://arxiv.org/pdf/1511.02786#page=17) **for the SDP 1 rounding statement of Theorem 1.4**. It does not decide whether there is a comparable polynomial guarantee relative to the true optimum rather than a feasible SDP objective, and it does not prove a matching full exponential lower bound.

## 2. Graph and actual induced spectra

Take two full binary trees of height $H$, with roots at depth zero and leaves at depth $H$ on each side. Join their roots by one edge. At each leaf position replace that leaf by a copy of $K_4$ with one edge subdivided once: delete an edge, insert a vertex on it and connect this new vertex to both former endpoints. The new vertex, called position zero, receives the edge from the former leaf's parent. Label the four other positions $1,\dots,4$ consistently. Every resulting vertex has degree three: the roots have the joining edge, the internal nodes have one parent and two children, and each leaf gadget has four internal degree-three vertices and the degree-two subdivision vertex with one parent edge. The graph is connected and simple. Each side has $2^H-1$ ordinary vertices and $5\cdot2^H$ gadget vertices.

Contract each gadget to its leaf position, retaining all ordinary nodes, to obtain the **skeleton tree**. Each skeleton node represents a bag of at most five original vertices. Every tree edge represents exactly one original edge between bags.

For an induced set $B$ of size $b\ge3s/8$, weight each skeleton node by its number of retained vertices. Choose a weighted centroid: deleting it leaves components of weight at most $b/2$ (walk into any heavier component until none remains; no edge can be retraced). There are at most three such components and the centroid bag weighs at most five. Thus the heaviest remaining component gives a subset $U$ of the retained vertices with
$$
 b/6\le(b-5)/3\le |U|\le b/2.
$$
Here $b\ge10$. Its edge boundary inside $B$ has size at most one. Testing with the centered indicator of $U$ yields
$$
 \lambda_2(L_{G[B]})\le b/(|U|(b-|U|))\le 12/b\le32/s .
$$
This applies even if $B$ is disconnected or intersects a gadget only partially.

For the lower bound on $\Lambda_s$, take the first $k$ ordinary levels of one tree, an induced full binary tree on $s=2^k-1$ vertices. For a function $f$, telescope to its root $o$. Along each root path the squared difference is at most
$$
 \left(\sum_{j\ge1}2^{-j/2}\right)
 \sum_{e\ \text{on path}} 2^{j(e)/2}|\nabla_e f|^2 ,
$$
where $j(e)$ is the depth entered and $|\nabla_e f|$ the absolute endpoint difference. The first factor is less than three. At most $2^{k-j}$ paths use an edge entering depth $j$. Summing gives
$\sum_i|f_i-\bar f|^2\le\sum_i|f_i-f_o|^2\le 3\cdot2^k\sum_e|\nabla_e f|^2$.
This proves the lower bound in (2).

## 3. A feasible fractional solution

Write $a=1+1/k$, $z_d=(a/2)^d$ and $L=2k^2$. Assign each vertex on either side density $z_i=z_d$ at its depth $d$; all gadget positions have depth $H$. Take
$$
 x_{ij}=\min(z_i,z_j)\quad(ij\in E).
$$
Thus an edge entering depth $j$ has weight $z_j$, an internal gadget edge has weight $z_H$, and the root-joining edge has weight one. All $x$ are positive. The two demand systems below are defined independently within each side; the joining edge carries no routed demands.

**Same-level demands.** At every depth $d\ge k$ group positions according to their ancestor at depth $d-k$. At depth $H$ do this separately for each of the five gadget labels; at ordinary levels there is just one label. Every group has $2^k=s+1$ members. For each unordered pair of distinct vertices in that group put $y_{ij}=z_d/s$.

**Shallow-to-deep demands.** Each ordinary vertex $u$ at depth $0\le d<k$ is paired with each of its $2^L$ descendants $v$ at depth $d+L$, with $y_{uv}=z_d/2^L$. These destination depths are at most $H-1$, so every destination is an ordinary vertex. The pair is unordered: this demand contributes to both endpoint row sums. No pair also belongs to the same-level system. All other entries, including the diagonal, are zero.

Every row has $p_i\ge z_i$: the top $k$ levels send total $z_i$ to descendants, and every other vertex has $s$ same-level partners. This covers both roots despite $x=1$ on their joining edge. Each same-level pair respects the spread bound at both endpoints. For a shallow-to-deep pair,
$$
 y_{uv}=\frac{z_d}{2^L}=\frac{z_{d+L}}{a^L}
          \le\frac{z_{d+L}}{s}\le\frac{z_d}{s},
$$
because $(1+1/k)^k\ge2$ and $L=2k^2$. Hence the row and spread constraints of (1) hold exactly. There is no need to add same-depth partners beyond the two roots, to introduce loops or to renormalize rows.

## 4. Routing the two systems

For an arbitrary real function $f$ let $E_x(f)=\sum_{e\in E} x_e|\nabla_e f|^2$ and $E_y(f)=\sum_{i<j} y_{ij}(f_i-f_j)^2$.

Route a same-level pair through its skeleton path; at a terminal gadget use a fixed shortest path from the endpoint to position zero, of length at most two. Every route thus has length at most $2k+4\le3k$. Cauchy–Schwarz along each route bounds the contribution by its length times its demand times the sum of squared edge differences.

For a skeleton edge entering depth $j$ within one side, a demand at depth $d$ can use that edge only if $d\ge j>d-k$, and then exactly one endpoint is below the edge. There are at most $5\cdot2^{d-j}$ possible endpoints there. Each has total same-level demand $z_d$. Thus the unlengthened load on this edge is at most
$$
 \sum_{j\le d\le\min(H,j+k-1)} 5\cdot2^{d-j}z_d
 \le5z_j\sum_{r=0}^{k-1}a^r\le15kz_j,
$$
where levels $d<k$ can simply be included as overestimates, and $a^k\le e<3$. An internal gadget edge can be used only by paths with an endpoint in that gadget, of total demand at most $5z_H$. Consequently the entire same-level system costs at most $45k^2 E_x(f)$.

A shallow-to-deep demand uses its unique downward path. Number the steps $h=1,\dots,L$ starting at the source. Instead of paying the full path length, use
$$
 (f_u-f_v)^2
 \le \left(\sum_{h=1}^L a^{-h/2}\right)
             \sum_{h=1}^L a^{h/2}|\nabla_{e_h} f|^2
 \le 3k\sum_{h=1}^L a^{h/2}|\nabla_{e_h}f|^2 ,
$$
since $\sum_{h\ge1}a^{-h/2}=1/(\sqrt a-1)=k(\sqrt a+1)\le3k$. Fix an edge entering depth $j$. To use this edge at step $h$, the source must be its unique ancestor at depth $d=j-h$ and must have $0\le d<k$. For such a source exactly $2^{L-h}$ destinations lie below the edge. Before applying the path multiplier their total demand is
$$
 2^{L-h}\frac{z_d}{2^L}=a^{-h}z_j .
$$
The total coefficient on this edge after weighted Cauchy–Schwarz is at most
$3k z_j\sum_{h\ge1}a^{-h/2}\le9k^2 z_j$.
Neither the root-joining edge nor an internal gadget edge is used here.

We have proved $E_y(f)\le54 k^2 E_x(f)$ for every $f$. This gives (1) even at $\lambda=1/(108k^2)$ if the demand sum in the PSD constraint is taken over ordered pairs rather than unordered pairs. This construction works with arbitrary large rational bit denominators but all data for finite $k$ are explicit.

## 5. Matching order of the SDP optimum

Now take **any** feasible $x,y,\lambda$. Root the entire skeleton at the root of the first tree and attach a formal chain of ancestors above it to supply missing indices. For each skeleton node $v$ and $r=\lfloor k/4\rfloor\ge4$ set
$$
 F_v=\sum_{j=0}^r b_j\, e_{\operatorname{anc}_j(v)},\qquad
 b_j=\min(j,r-j),
$$
where $\operatorname{anc}_0(v)=v$ and the basis indexed by real and formal skeleton nodes is orthonormal. Give each original vertex the vector of its bag. All squared norms equal $B=\sum_{j=0}^r b_j^2\ge r^3/64$, by considering indices between $r/4$ and $3r/4$. Along any skeleton edge the two lists shift by one; since $b_0=b_r=0$ and adjacent coefficients differ by at most one, squared distances are at most $r$. Within a bag the distance is zero.

At skeleton distance greater than $2r$ the supports of the vectors are disjoint, so squared distance is $2B$. Each skeleton ball of radius $2r$ contains at most $3\cdot2^{2r}$ nodes by the degree-three bound. Their bags contain at most $15\cdot2^{2r}\le s/2$ original vertices for $k\ge16$. By $s y_{ij}\le p_i$ at least $p_i/2$ of each row goes to vertices outside this ball, even if diagonal demands are allowed. Consequently
$$
 \sum_{i<j}y_{ij}\|F_i-F_j\|^2\ge \frac B2\sum_i p_i,\qquad
 \sum_{e=ij}x_e\|F_i-F_j\|^2\le r\sum_e x_e\le\frac{3r}{2}\sum_i p_i .
$$
The last inequality follows from cubicity and $x_e\le p_i$ at each endpoint. Summing the PSD constraint on the coordinates of $F$ and using $\sum_i p_i>0$ yields $\lambda\le3r/B\le192/r^2\le4800/k^2$ since $r\ge k/5$. An ordered demand sum only strengthens this upper bound. This completes (2).

## 6. What the example separates

[Oveis Gharan–Rezaei, Theorems 1.5 and 5.1](https://arxiv.org/pdf/1511.02786#page=16) obtain an $\Omega(\min(\log(1/\delta),\Delta))$ gap using a hypercube blowup, with $\delta=2^{-\Delta}$ in their explicit example, and true optimum $O(1)$ against SDP value $\Omega(\Delta)$. Our parameters instead keep degree three, allow the relaxed size from their rounding theorem, and give a superpolynomial loss in the two parameters $\Delta/\lambda$ and $\log(1/\delta)$. For any other **fixed positive fraction** of $s$ the same centroid argument works with changed constants. The size slack therefore cannot repair SDP 1 in this range.

All claims concern the displayed relaxation. In particular the example neither precludes a polynomial-in-$\Delta/\Lambda_s$ dependence for unrestricted algorithms nor contradicts a degree-independent guarantee of order $\delta\Lambda_s$ relative to the actual optimum.

## 7. Exact finite diagnostics

Run `python3 check-cubic-sdp.py` from this directory. The script constructs the k=2 toy graph (12,286 vertices and 18,429 edges) and checks all 19,956 demand pairs and their routes. Its compressed rational checks cover representative theorem parameters k=16 through 128 without materializing the huge graphs. These are diagnostics for the analytic proof, not an enumeration of all parameters.
