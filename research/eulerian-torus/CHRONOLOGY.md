# All planar excursion exponents: only 0 and 2

Research draft. Proposed proof, pending independent review.

This strengthens [PLANAR.md](PLANAR.md) for the bidirected $N$-by-$N$ torus. The question here is [Aldous–Yu (2014), p. 4, display (4)](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf#page=4), concerning the logarithm of the second longest excursion. We obtain joint convergence and exclude the entire open interval $(0,2)$ from the limiting support. We do **not** determine whether both endpoint values occur for the second longest excursion.

Write $L_1\ge L_2\ge L_3\ge L_4$ for the excursion lengths from $o$ in a uniform Eulerian circuit, and $l=\log N$.

**Theorem.** There is a constant $A<\infty$ such that for every $J_N\to\infty$,
$$
 \Pr(\exists i:\ J_N\le L_i\le N^2/l^A)\longrightarrow0.           \tag{C1}
$$
For a random $S_2\in\{1,2,3,4\}$,
$$
 \left(\frac{\log L_i}{\log N}\right)_{i=1}^4
     \Longrightarrow (2\mathbf1_{i\le S_2})_{i=1}^4.              \tag{C2}
$$
Here $4-S_2$ is specified by the successive limits of the bounded-length counts in §5. We make no claim about a one-big-excursion law or exact scales within logarithmic factors.

The point missing from a spatial gap alone is **time**. We use the varying last-exit tree of the circuit. For two anchors $a,b$ we keep track of the position on the tree path $[a,b]$ to which the moving root projects. Its expected variation is small by an averaging identity over unicycles, even though the tree itself changes. We use planar uniform spanning tree (UST) estimates for the geometry.

## 1. Local comparison of UST laws

We first record a consequence of the trace estimate (P3) of [PLANAR.md](PLANAR.md). In a square of radius $r$, the law of the UST edge set restricted to that square is bounded above by a constant times its law for the ordinary UST on $\mathbb Z^2$, provided an unmodified concentric square of radius $100r$ is present, with arbitrary connected exterior attached through its outer boundary. We need this for the torus and also the torus with a path outside the larger square contracted to a single vertex. Parallel edges are distinguished and loops discarded. The comparison holds for any event determined by the inner edges, with a universal constant.

Here are details. Use the split at the boundary $B$ of the inner square as in [PLANAR.md](PLANAR.md). Give the inner edges arbitrary positive weights and ground a vertex of $B$. By the matrix-tree theorem and elimination of the other exterior vertices, the weighted tree sum is an exterior factor independent of the inner weights times the grounded determinant of the inner Laplacian plus the exterior response $\Lambda$ on $B$. This response lies between the free and constant-wired responses $\Lambda_0,\Lambda_1$ for the annulus, by discarding exterior edges or extending constantly. Take the outer radius $100r$. If desired, the outer boundary edges alone can be included with the annulus, whose interior embedding is unmodified.

Uniformly in the inner weights the ratio of this determinant to the one using $\Lambda_0$ lies in $[1,C]$. Indeed interpolate by $H=\Lambda-\Lambda_0$. In the logarithmic derivative decompose $H$ as a sum of $yy^T$ with $y$ perpendicular to constants on $B$. Each contribution is at most $y^T\Lambda_0^+ y$ as in §1 of [PLANAR.md](PLANAR.md): solve with the grounded coordinate zero, use nonnegativity of the inner energy, and note that the full scalar product with $y$ is unchanged. The sum is bounded by (P3). The finitely many small radius cases can equivalently use finiteness of the same trace. Thus two exteriors give uniformly comparable **normalized** weighted sums, dividing by their sums at unit inner weights.

For any specified restriction of the tree to the inner edges this comparison passes to its probability: put weight $t$ on the required present edges and $t^{-1}$ on the required absent edges, divide by $t$ to the power of the number required present, and let $t\to\infty$. Sum over individual restrictions. Taking the other exterior along an exhaustion tending to the planar UST proves the claim. Here one can use the ordinary wired exhaustion, which gives the unique planar UST limit by recurrence (equivalently Wilson's algorithm rooted at a fixed vertex, for which the finite sample walks hit the root before exiting expanding boxes with probability tending to one).

## 2. Geometry estimates

Use $d_\infty$ for the lattice or torus maximum-coordinate distance, $d_T$ for tree distance, and $\kappa=5/4$. Write $\lesssim_*$ for a bound up to a fixed constant and fixed powers of $l$, and similarly $\gtrsim_*$. The inputs we use for the ordinary UST $\mathcal U$ of $\mathbb Z^2$ are:
* $\Pr(d_{\mathcal U}(x,y)<\lambda^{-1}d_\infty(x,y)^\kappa)\le C\exp(-c\lambda^4)$ for $\lambda\ge 1$;
* for adjacent $x,y$ and $t\ge2$,
$\Pr(d_{\mathcal U}(x,y)\ge t)\le C(\log t)^C t^{-(2-\kappa)/\kappa}$;
* the lower tail for intrinsic ball volumes,
$\Pr(|B_{\mathcal U}(x,D)|\le\lambda^{-1}D^{2/\kappa})\le C\exp(-c\lambda^{1/9})$ for $\lambda,D\ge1$.

See [Barlow, Croydon and Kumagai, arXiv:2104.03462, Theorem 1.6(a), Proposition 2.11 and Remark 4.2](https://arxiv.org/pdf/2104.03462#page=4), using only the indicated upper bounds on probabilities. For the volume estimate see [Barlow and Masson, Theorem 1.2, (1.6)](https://arxiv.org/pdf/0912.4765#page=3) with the growth normalization as in Barlow–Croydon–Kumagai (1.1) and the discussion there. Constant changes in the thresholds or volume convention do not matter after changing the constants.

Let $T$ be a torus UST. With failure probability smaller than every inverse power of $N$, it has both properties
$$
 \begin{split}
 d_T(x,y)&\ge c_0 d_\infty(x,y)^\kappa/l \quad\text{for all }x,y,\\
 |B_T(x,D)|&\ge D^{2/\kappa}/l^{20} \quad\text{for all }x,
 \qquad D=\lfloor (N/l)^\kappa/l^3\rfloor.                        \tag{C3}
 \end{split}
$$
Indeed, for each $x$ and integer $r\le N/1000$, reaching the boundary of the radius $r$ square by a tree path of length less than $r^\kappa/l$ staying in the square is a local event. Use §1, the first estimate and a union bound over boundary points, radii and centers. First hits of squares then give the first assertion also at larger distances by stopping at radius $\lfloor N/1000\rfloor$ and taking a small absolute $c_0$. For the second assertion use the third estimate with $\lambda=l^{20}$. To test locally, count vertices reached in at most $D$ steps by tree paths staying inside the square of radius $\lfloor N/l\rfloor$ (for sufficiently large $N$). In the planar UST this test can miss points of the ball only if a short path reaches the boundary, already controlled by the first estimate. Use §1 again and a union bound.

Consequently on (C3) the tree diameter is $\lesssim_* N^\kappa$: pack disjoint balls of radius $D$ along a diameter path, taking every $2D+1$ steps, and use the volume bound. Every tree path $P$ has
$$
 |\{x:d_\infty(x,P)\le r\}|\lesssim_* N^\kappa r^{2-\kappa}
        \quad (1\le r\le N).                                      \tag{C4}
$$
In fact cut the path into pieces of tree length at most $c_0 r^\kappa/l$ (use single vertices if this is less than one). Each fits in a radius $r$ square by (C3), and $\lesssim_* (N/r)^\kappa$ pieces suffice.

## 3. How often an adjacent detour hits a given anchor path

Fix any $a,b$ on the torus. Let $P=[a,b]_T$ be the unique UST path, and independently of $T$ take a uniform directed lattice edge $(u,v)$. We claim
$$
 \Pr\big([u,v]_T\text{ and }P\text{ share an edge}\big)
       \lesssim_* N^{-(2-\kappa)} .                               \tag{C5}
$$
Condition on $P$. The remainder of $T$ has the law of a UST with $P$ contracted, by the bijection for trees containing that path. At distance $r=d_\infty(u,P)$ sufficiently large, a necessary condition for sharing an edge is that $u,v$ are not connected within the square of radius $s=\lfloor r/200\rfloor$ about $u$ by the tree edges there. This event is unchanged by the contraction, which is outside the square of radius $100s$. By §1 its conditional probability is bounded by a constant times the same probability in $\mathcal U$. In $\mathcal U$ a detour reaching distance $s$ requires either tree distance at least $s^\kappa/l$ between the neighbors or a short tree path from $u$ to the boundary of that square. The first two estimates of §2 bound their total probability by $\lesssim_* r^{-(2-\kappa)}$, also valid trivially for small $r$ with $r$ replaced by $1+r$. Here if $s^\kappa/l<2$ use the trivial bound, absorbed by logarithms.

Thus on paths $P$ satisfying (C4) we can sum the bounds for $u$ in dyadic distance shells and divide by $N^2$, obtaining (C5). Paths violating (C4) have superpolynomially small probability by (C3). There is no conditioning on good geometry of the **remaining** tree when applying the local comparison.

## 4. A dynamic UST and the variation identity

Choose a uniform start among all the directed arcs of the uniform circuit, and denote the successive vertices by $X_i$, periodically. Use the tree $T_i$ of last exits obtained by reading the entire circuit starting at time $i$, oriented toward $X_i$. For each fixed $i$, $X_i$ is uniform and conditional on $X_i=u$, the underlying undirected $T_i$ is a uniform spanning tree independent of the uniform neighbor $X_{i+1}$. Indeed, the standard last-exit bijection orders all outgoing arcs at each vertex with the tree exit last at nonroots, and has an unrestricted order at the root. All tree choices have equally many orderings. See also the argument in §3 of [PROOF.md](PROOF.md) with one boundary. No independence at multiple times is required.

From $i$ to $i+1$, with $X_i=u$ and $X_{i+1}=v$, insert the arc $u\to v$ and delete the previous outgoing tree arc at $v$. This follows by moving the first step to the end of the tour. For anchors $a,b$ let $C_i(a,b)$ be the tree junction of $a,b,X_i$ in $T_i$ (the projection of the root onto the anchor path), and put
$$
 F_i(a,b)=d_{T_i}(b,C_i(a,b)).
$$
We claim
$$
 \mathbb E|F_{i+1}(a,b)-F_i(a,b)|
 \le 2\,\Pr\big([u,v]_T\text{ and }[a,b]_T\text{ share an edge}\big),
                                                                    \tag{C6}
$$
where the right side uses the independent choices of (C5).

Indeed the inserted arc gives a directed cycle of length $k$, possibly two if the undirected edge already belonged to the tree. The other arcs point into this cycle. Conditional on the resulting directed unicycle, the distinguished inserted arc is uniform on its cycle: deleting any such arc gives a possible original rooted tree with that chosen outgoing step, each of the same probability. The new tree instead deletes the **next** cycle arc. Each vertex projects along its attached tree to a unique cycle vertex. If the projections of $a,b$ coincide, $F_i$ is independent of the break of the cycle. Otherwise $F_i$ equals the distance from $b$ to its projection plus either zero or the oriented cycle distance from the projection of $b$ to that of $a$, according to their order on the cycle opened at the break. Moving the break one step changes this order for at most two possible distinguished arcs, and the jump is at most $k$. The projections differ exactly when the original anchor path uses an edge of the tree path $[u,v]_T$, since the latter is the cycle minus the inserted arc. This proves (C6), also for a two-cycle.

## 5. From displacement to length

Let $t\le4N^2$ be a positive integer. By (C5)–(C6),
$$
 \mathbb E\left[\frac1{N^4}\sum_{a,b}\sum_{i=0}^{t-1}
       |F_{i+1}(a,b)-F_i(a,b)|\right]\lesssim_* t N^{-(2-\kappa)}.
                                                                    \tag{C7}
$$
With superpolynomially small failure probability all the trees in the circuit satisfy (C3) by the union bound. On this good event suppose some $j\le t$ has
$d_\infty(X_j,X_0)\ge N/l^{1/4}$.
Take $a\in B_{T_0}(X_0,D)$ and $b\in B_{T_j}(X_j,D)$. Each of these sets has size $\gtrsim_* N^2$. They lie in spatial squares of radius $N/l$ around their centers by (C3). Hence $d_\infty(a,b)\ge N/(2l^{1/4})$ for large $N$ and
$$
 F_0(a,b)\ge d_{T_0}(a,b)-D\ge c_0(N/(2l^{1/4}))^\kappa/l-D,
 \qquad F_j(a,b)\le D .
$$
The difference is $\gtrsim_* N^\kappa$. By taking all these anchor pairs the random variable inside the expectation of (C7) is $\gtrsim_* N^\kappa$. The anchor pairs may depend on the tour, since (C7) sums over all of them. We conclude that for some finite $C$,
$$
 \Pr\left(\max_{0\le j\le t}d_\infty(X_j,X_0)\ge N/l^{1/4}\right)
    \le C l^C t/N^2+o(1).                                         \tag{C8}
$$
By translation invariance this holds also conditional on $X_0=o$, in which case the first excursion is uniform among the four there. Choose $A>C+1$ and $t=\lfloor N^2/l^A\rfloor$. Multiplying by four, with high probability every excursion of length at most $t$ from $o$ has radius at most $N/l^{1/4}$. Those radii are tight by (P1) of [PLANAR.md](PLANAR.md), and bounded radius bounds length by the number of available arcs. This proves (C1).

Finally the counts of lengths at most a fixed integer $J$ have limiting laws as $N\to\infty$: prescribe compatible families at the four specified departures as in §6 of [PROOF.md](PROOF.md). To detail the argument, the torus Green kernel killed at $o$ at discount one is the four-term combination of nonconstant Fourier sums in that section. Although the sums separately diverge, the combined numerator is a product of two character differences, so is $O(|\theta|^2)$ for fixed lattice vertices at low frequency. The denominator is comparable to $|\theta|^2$ and the Riemann limit exists. Thus all finite-row ratios converge even for families using all root departures. The limiting counts increase stochastically with $J$; denote their limiting law by $4-S_2$. Statement (C1) and the same divergent-cutoff argument as in §6 of [PROOF.md](PROOF.md) show that lengths at most $N^2/l^A$ have this limiting count law and are tight on this event in the sense that the probability of any such length exceeding $J$ goes to zero in the successive limits. The remaining lengths have logarithmic ratio tending uniformly to 2, and at least one exists since the lengths sum to $4N^2$. This proves (C2).
