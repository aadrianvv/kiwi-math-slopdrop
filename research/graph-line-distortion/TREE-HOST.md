# Polylogarithmic approximation into every fixed tree topology

Research draft. Proposed proof, not externally reviewed. This note uses the [line algorithm](POLYLOG.md), whose sections and equations are denoted by a prefix L.

**Theorem.** Fix a finite tree $H_0$ with at least one edge. For an arbitrary connected unweighted input graph $G$ on $n\ge2$ vertices, let $c$ be the infimum of the multiplicative distortions of embeddings of its vertex metric into subdivisions of $H_0$, with freely chosen positive edge lengths. There is a randomized expected polynomial-time algorithm returning a noncontracting embedding into such a subdivision with distortion
$$
 c\,\log^{O_{H_0}(1)}(2n).
$$
The constants and running-time exponent can depend on $H_0$. This is about the **host** topology, not a tree or bounded-treewidth restriction on $G$. By trying finitely many reduced topologies it applies to a host with any fixed bound on its number of leaves (at least two).

[Carpenter, Fomin, Lokshtanov, Saurabh and Sidiropoulos, *Algorithms for low-distortion embeddings into arbitrary 1-dimensional spaces*, Theorems 5.12 and 6.1](https://arxiv.org/pdf/1712.06747#page=2) give a polynomial-in-optimum distortion algorithm and an exact algorithm parameterized by host and distortion, for general fixed subdivision hosts. Our claim is a polylogarithmic **factor** for every fixed tree host; the dependence on the host in the polynomial running time is not an FPT claim. The problem of choosing an unrestricted target tree is different.

A vertex near a branch has no known arm, and several branch vertices may be close in the input graph even if the corresponding host paths are long. We do not contract such junctions. Instead we construct fractional coordinates on all host edges. To reconstruct a point, compare weighted distances to leaves: a maximizing pair selects a path, and on that path the output varies linearly with private noise from a single edge. The key is to show that the relevant private coefficient cannot be blocked unless the vertex is close, in the rounding metric, to a marked host vertex.

## 1. Representatives and coarse projections

Try all reduced tree types $H$ obtained from the minimal subtree spanned by input images, suppressing degree-two vertices. There are only finitely many, since intersecting the spanned subtree with an edge gives an interval; any such type can be realized in $H_0$ by subdividing and adding unused parts. A path type is handled by the line theorem. In the rest $H$ has $k$ edges, no vertices of degree two, and an internal vertex. The notation $P_*$ permits a fixed polynomial in $\log(2n)$ with constants depending on $H$.

Try integer $1\le D\le4n$. A doubled-tree traversal gives a line layout of distortion at most $2n$, so a witness with $D=O(c)$ is included by rounding up the bound of a sufficiently good embedding. Scale this noncontracting witness by $1/D$, obtaining a map $t$ to a metric realization of $H$ with edge jumps at most one on $G$ and $d_G(x,y)\le Dd_H(t_x,t_y)$. Interpolate each graph edge along the tree geodesic; the image contains the spanned subtree. For each host vertex $u$, including each leaf, guess one input vertex whose image is within one of $u$. Add a **distinct** auxiliary vertex named $u$ to $G$ with a single unit edge to its guessed representative. There are $n^{k+1}$ choices, allowing repetitions. Let $X$ be the resulting vertex set, $n'=|X|$ and $d$ the augmented graph metric. Original distances are unchanged. Map each auxiliary vertex to its corresponding tree point. The witness has edge jumps at most one and
$$
 d(x,y)\le Dd_H(t_x,t_y)+4D \qquad(x,y\in X).
 \tag{1}
$$
In particular a graph path whose interpolated image passes $t_x$ has a vertex within $5D$ of $x$.

For a host edge $e=uv$ fix an arbitrary graph geodesic $P_e$ from $u$ to $v$, and set
$$
 m_e=d(u,v),\qquad
 \rho_e(x)=\tfrac12(d(u,x)+m_e-d(v,x)),\qquad
 R_e(x)=\min\{(\rho_e(x)/D-10)_+,\ (m_e/D-20)_+\}.
 \tag{2}
$$
Both coordinates lie between their endpoint values, reverse by subtraction from their total, and have graph-edge jumps at most one. The witness coordinate $t_e(x)$ is distance from $u$ along $e$ to the projection of $t_x$ to the closed edge. The $u$-side of $e$ is the component containing $u$ on deleting $e$ from the combinatorial tree, and analogously for $v$.

* If $t_e(x)=0$, then $\rho_e(x)\le5D$: a geodesic from $x$ to $v$ comes within $5D$ of $u$, by (1). The reverse statement holds at the other endpoint. Thus $R_e$ takes the proper endpoint value on every auxiliary vertex. If $\rho_e(x)>10D$, then all projections on **other** edges of the $u$-side equal those of $u$, and likewise $R_g(x)=R_g(u)$ on each such edge $g$.
* If $\rho_e(y)>\rho_e(x)+10D$, then $t_e(x)\le t_e(y)$. Otherwise both projections would have to be interior by the preceding endpoint bounds. Then the points themselves are on $e$; a shortest graph path $u$ to $x$ passes within $5D$ of $y$ and one from $v$ to $y$ within $5D$ of $x$. Substitution in (2) contradicts the gap.
* Every $x$ with $t_x$ on the closed edge $e$ is within $5D$ of $P_e$. The path index of such a nearby vertex differs by at most $5D$ from $\rho_e(x)$ since $\rho_e$ is 1-Lipschitz. Consequently
$$
 d(x,y)\le 50kD+\sum_{e\in E(H)}|\rho_e(x)-\rho_e(y)|.
 \tag{3}
$$
Indeed split the tree path between the images at intervening host vertices. For a portion in one edge use the corresponding two graph vertices (an endpoint of the whole trip or an auxiliary vertex) and route via $P_e$, paying at most $20D$ plus the difference of their $\rho_e$ values. Replacing an intervening endpoint's value by that of $x$ or $y$ on its side costs at most $5D$ each. Coincident images are covered directly by (1).

Check the observable conditions: (3), coverage by the $5D$-neighborhoods of the geodesics, the stated endpoint values of $R_e$ at auxiliary vertices and the forced $R_g$ equalities in the first bullet, in both orientations. Reject on failure. The assertions about unknown $t_e$ are used only to verify feasibility.

## 2. Local labels and the base polytope

Set $\Delta=10^9(k+1)^4$ and $C_0=10^6\Delta$. On each $P_e$ take both endpoints and intermediate anchors so that all gaps are between $32D$ and $64D$ except when the whole path is shorter than $32D$. One can take multiples of $32D$ and merge a short final piece with the preceding gap. Every vertex is within $70D$ of an anchor. Use the spanning-tree list from L§1 on the augmented graph, with stretch bound $W$. At each anchor take a ball of radius $100\Delta D$, with the labels of L§1: for each listed tree rooted there use the induced forest in the ball; a label $a$ is a vertex $z_a$ in this forest, with descendant set $F_a$ including itself, and weight $p_a$ reciprocal to list length. Each vertex is a label vertex with weight at most $Q=100k\Delta$, since on each geodesic its ball centers lie in a subpath of length at most $200\Delta D$. Its weight is at least one.

Take $K=10^9(k+1)^5\Delta^2 W D$. In the witness let $J_a$ be the minimal subtree containing the images of $F_a$. For any fixed target point the weight of labels with $J_a$ containing it is at most $K/(100k)$. Indeed the interpolated forest subtree is connected, so each such $F_a$ has a vertex within target distance one of the point. Fix a ball and take all such vertices in it independently of the listed tree. They connect to the anchor in the augmented graph at cost at most $10^3(k+1)\Delta D$: in each host edge their **original** vertex images lie in an interval of length at most two, so order within it at cost at most $2D$ by original non-contraction; connect each group and each of the at most $k+1$ auxiliary vertices individually to the anchor at cost at most $100\Delta D$ per group or auxiliary vertex. The expected union of tree paths to the fixed terminals uses at most one plus $W$ times that cost in vertices. It contains every counted label vertex for that ball. Contributing anchors are pairwise within graph distance $200\Delta D+6D$ by (1), so at most $100k\Delta$ anchors contribute. These estimates prove the bound. The same argument bounds the total weight of label vertices mapping into a unit-radius target ball by $K/(100k)$.

Use $M,B,N,s_j$ of L§2 with $n'$ replacing $n$ and with $M$ increased to $4096(k+1)^2\lceil\log_2(2n')\rceil$ before defining the others. Use on $X$ the base variables $\sigma_j,\chi_{j;i,b}$ and constraints (L2), (L4) **without** the order part of (L2), keeping the edge bound. Keep the path tests (L5)–(L6) with the same slack and the adaptive search of L§8.

For their witness take $\sigma_j(x,y)=\min(1,d_H(t_x,t_y)/s_j)$. For $\chi_{j;i,b}$ first collapse the complement of the open target ball of radius $2s_i$ about $t_b$ to one point (minimum of original distance and sum of distances to the complement, using infinity for the empty set), then scale and cap. The length of a tree path after collapse is bounded by its length in the ball. Integration of the load on $J_a$ proves the diameter budgets: target length in the ball is at most $4ks_i$, and total target length at most $kn'$ by connectedness and the edge bound on the spanned subtree. A target ball of radius $s_j$ is covered by at most $k(2s_j+1)$ unit balls, proving the volume constraint. As in L§2, when all earlier centers are close, the radial distance from the starting point divided by the current scale and capped at one is constant on each earlier collapsed set. This gives the identical first-failure proof of (L6).

For each host edge $e=uv$ at each level add a pseudometric $\sigma_{j,e}$ satisfying
$$
 0\le \sigma_{j,e}\le\sigma_j,\qquad \sigma_j\le \sum_e\sigma_{j,e}.
 \tag{4}
$$
The witness uses capped distance in $t_e$ divided by $s_j$; tree distance is the sum of the uncapped edge-coordinate differences. For each pair of points forced to have equal $t_e$ by the first bullet of §1 impose zero $\sigma_{j,e}$-distance. Explicitly, every auxiliary vertex on the $u$-side is at zero distance from $u$ in this pseudometric; if $\rho_e(x)>10D$, require $\sigma_{j,g}(x,u)=0$ on every edge $g$ of the $u$-side. Apply also the reversed rules.

Order points for edge $e$ by $x\prec_e y$ if $\rho_e(y)>\rho_e(x)+10D$, additionally putting $u$ first and $v$ last (strict order for distinct points). Impose the order part of (L2) for $\sigma_{j,e}$ in this order, and the signed scalar constraints (L3), including their separate graph-edge jump bound, at every anchor along $P_e$ with this pseudometric and order. These are valid by §1: take signed clipped differences of the projected clocks as in L§2. An interval of projected values on $F_a$ with positive length has its interior along $e$ in $J_a$. The load estimate thus proves the same oscillation budget (L3) by integration.

## 3. Directional profiles and suppression

Use $\alpha=1/(100M)$ and modify the smaller parameters of L§§4–5 to
$$
 \lambda=\alpha/(10^5 k),\quad v_j=s_j\lambda/(1000 k),\quad
 u_j=v_j/(100M),\quad p_j=u_j/(8M),\quad q_j=v_j/(8M),\quad
 \theta=\lambda/(1000 k M).
$$
The required $p_j\ge10s_{j+1}$ for $j<N$ and all polylogarithmic scale ratios still hold. Use the L§4 nets, expanded by 50 indices and including both endpoints, on **each** host edge with its own $\sigma_{j,e},\prec_e$. The fine and coarse parameters are $\epsilon=\lambda/(10k)$ and $\epsilon=1000\lambda$. The individual $\beta$ coordinates, including threshold deletions, are as there. For each net include the sum divided by $C_0$, and let $\pi_j$ be the maximum absolute difference over all these coordinates at the level.

Here are details of the net estimates used in this setting.

* If $|\rho_e(x)-\rho_e(y)|\ge1000D$ and $\sigma_{j,e}(x,y)\ge10\epsilon$, an individual $\beta$ in that net has difference at least $.08s_j\epsilon$. The anchors between the two positions, omitting those within $10D$ of either position, must include a net anchor. Otherwise even the bracketing anchors immediately more than $10D$ outside the two positions exist, by endpoint expansion, and are covered by the same preceding greedy primary within $\epsilon$, as in L§4. This contradicts the ordered inequalities by comparison through that primary. The signed central transition then gives the jump. For a pair consisting of an endpoint and any vertex the same conclusion holds without the $\rho_e$ gap, using the endpoint's own profile and the endpoint order.
* For one net at most $C_0$ profiles vary on a graph edge or on any $F_a$. Indeed the span in $\rho_e$ is at most $200\Delta D$ on either set. Within this range and $10D$ of it the anchor spacing gives the count. On each exterior side the first and last varying anchors are within $\epsilon/10$ in $\sigma_{j,e}$ by their common sign and (L2); the interval between them contains at most one primary. Expansion adds only a bounded number as in L§4 part 3. Thus the normalized sums have graph-edge jumps at most one. On any set of $\pi_j$-diameter $\le6t$ the number varying per net is $O_H(1+t/(s_j\epsilon))$, by (L8): take the extreme $\rho_e$ values and, when far apart, all interior primaries strictly bracketed under $\prec_e$ except the first and last give jumps at least $.18s_j\epsilon$ between those points. Outside anchors obey the preceding exterior bound.

Call a pair remote in projection if some $e$ has $|\rho_e(x)-\rho_e(y)|\ge10^4D$. For L§5 use the suppression set
$$
 Z_j=\{z:\exists b\ \ \sigma_j(z,b)\le\lambda,\quad
           b\text{ auxiliary or }(z,b)\text{ remote in projection}\}.
$$
If $z\in Z_j$ and $\sigma_j(z,y)\ge\alpha/2$, we have $\pi_j(z,y)\ge4v_j$. To see this take an edge $g$ with $\sigma_{j,g}(z,y)\ge\alpha/(2k)$ by (4). If the witness $b$ is auxiliary then $z$ is within $\lambda$ in this pseudometric of an endpoint of $g$. This also holds when $b$ witnesses a remote pair on an edge $e\ne g$: one of $z,b$ is forced to the appropriate endpoint on $g$ by the side conditions. In either case the endpoint profile in the coarse net separates this endpoint from $y$. Its change from the endpoint to $z$ is at most $2s_j\lambda$ by (L3), so the bound follows.

In the remaining case the remote gap is on $g$ itself. Take two path anchors strictly between $z,b$ under $\prec_g$, near the quarter and three-quarter positions of the gap. They are more than $2000D$ apart in $\rho_g$. Each is within $\lambda$ of $z$ in $\sigma_{j,g}$ by order. One anchor has $\rho_g$ gap at least $1000D$ from $y$ and pseudometric gap at least $\alpha/(2k)-\lambda$. Its comparison with $y$ in the coarse net therefore gives a profile jump at least $.08s_j(1000\lambda)$, which again transfers to $z$ with loss at most $2s_j\lambda$.

Apply L§§5–6 unchanged with these profiles, suppression sets and constants. In particular, in (L11) the extra localization to a $\pi_j$-cell of diameter $<v_j$ gives separation from a nearby suppressed point by the just-proved estimate. The common deletion and earlier-scale taper charges are the same, and the individual profiles used in the density proof cost a sum over the $2k$ nets at a given level. This gives (L13) with the present $K$ and $p_a$. Enlarge the final pseudometric by taking its maximum with all absolute differences of $R_e$, and call the result $\delta$. We still have $\delta\le d$ and, writing $h_a=\max(1,\operatorname{diam}_{\delta} F_a)$,
$$
 \sum_{\substack{z_a\in B_\delta(x,t)\\ R\le h_a<2R}}p_a\ \le\ P_* K t/R
 \qquad (1\le R\le n'\text{ dyadic},\ t\ge R).
 \tag{5}
$$
Indeed each $R_e$ has oscillation at most $200\Delta$ on $F_a$ by (2), so larger diameter classes are unchanged and smaller ones use the total ball-weight bound from (L13) at scale one, with a constant loss.

## 4. Edge scores

Put $T=10C_0M$. For each edge in one fixed orientation define
$$
 b_e(x)=T R_e(x)+\sum_{j,\ \beta\text{ on }e}(\beta(x)-\beta(u)),\qquad
 L_e=b_e(v).
$$
Use $L_e-b_e$ in the reverse orientation. Thus $0\le b_e\le L_e$ and every $b_e$ is $2T$-Lipschitz for $\delta$, by the normalized sums. If a side condition in §2 forces equality to the relevant endpoint, this equality holds also for $b_e$, by (L3) and the checks on $R_e$.

We shall use the following consequence:
$$
 \delta(x,y)\le \max_g |b_g(x)-b_g(y)|
 \quad\text{if either point is auxiliary or the pair is remote in projection}.
 \tag{6}
$$
Indeed, on each edge all summands have the same sign of change: in the auxiliary case one endpoint value is used, and for a remote difference on $e$ we have order on $e$ and the side conditions on all other edges. Thus every profile difference, normalized sum difference and $R_g$ difference is dominated. A nonzero localized bump difference at level $j$ has size at most $s_j\theta$, and requires $\sigma_j(x,y)>\lambda$ by suppression. For an edge $g$ with $\sigma_{j,g}(x,y)>\lambda/k$, apply the fine-net jump estimate. On the remote edge use the large gap, and on any other edge compare with an endpoint, since one of $x,y$ is forced there. This also works for an auxiliary pair. The jump dominates $s_j\theta$, proving (6).

Call $e$ long if $m_e\ge10^5D$. For each edge $g$ form a forbidden set $Y_g$: include every auxiliary vertex and every $y$ such that for some long $e=uv\ne g$, oriented with $g$ on the $u$-side,
$$
 \rho_e(y)\ge10^4D.
 \tag{7}
$$
Take the partitions of (L17) on $(X,\delta)$ with the same scales and padding, using $n'$ instead of $n$; let $L$ be their total number. For each $g$ take an independent perturbation $\psi_g$ as in (L17), putting $Y_g$ in the distance formula:
$$
 \psi_g(x)=\sum_A V_{g,A}\min\{U/(8M),\,\delta(x,(X\setminus A)\cup Y_g)\}.
 \tag{8}
$$
Here $A$ is a partition cell at scale $U$, and all coefficients are independent uniform on the grid there. Thus $\psi_g$ is $L$-Lipschitz for $\delta$ and zero on $Y_g$.

Set $A_0=100kL$. Give all host edges nominal lengths $\ell_e=A_0L_e$. Root the combinatorial tree at an internal vertex, and in orientations away from that root use scores
$$
 a_e(x)=A_0 b_e(x)+\psi_e(x).
$$
For this definition take the fixed orientations of the perturbations to be root-away. In the opposite direction use $\ell_e-a_e(x)$, i.e. negate the perturbation. On terminal edges, oriented toward the leaf, first use the same formula for $a_e$, then extend their actual lengths beyond the nominal $\ell_e$ as specified below, keeping these outward scores unchanged.

## 5. Reconstructing a point by two leaves

We give details also when some internal lengths are zero (in the intermediate metric they are contracted). Write $o$ for the internal root. For each leaf $l$ put $S_l(x)=\sum_{e\in o\leadsto l}a_e(x)$ using the path orientations. Temporarily extend the terminal edges, each to length
$$
 100k(1+\max_e\ell_e+Ln').
$$
This dominates the absolute sums of scores along any root-to-leaf path, since (8) vanishes on auxiliary vertices and $\delta\le d$. Write $d_*$ for the resulting tree distance. For input point $x$ minimize over tree points $p$
$$
 \max_l\{d_*(p,l)-r_l(x)\},\qquad
 r_l(x)=d_*(o,l)-2 S_l(x).
 \tag{9}
$$
A minimizing point $g(x)$ is the balancing point of a pair of **distinct** leaves maximizing $d_*(l,l')-r_l(x)-r_{l'}(x)$, allowing self-pairs in the comparison. Indeed all self-pairs are strictly inferior: by the extension, their values are at most $-2$ times the terminal length plus $4k(\max_e\ell_e+Ln')$, while the value for a distinct pair is at least $-2k\max_e\ell_e-4k(\max_e\ell_e+Ln')$. For half the maximum $s$, the numbers $r_l(x)+s$ are nonnegative radii of pairwise intersecting balls. Such balls in a tree have common intersection: root the tree and choose the deepest of their nearest points to the root; a shared point of its ball and any other shows that this nearest point lies in the other ball too. For a maximizing pair the radii sum exactly to the distance, forcing a unique point on the joining path, also when zero-length edges have been contracted. This proves the formula and gives a finite computation.

Consider an edge $e=uv$ oriented from an internal $u$. Use $l\in A$ or $l\in B$ for leaves on the $u$- or $v$-side, respectively. The coordinate of $g(x)$ projected onto this edge, measured from $u$, is
$$
 [Z_e(x)]_{[0,\ell_e^*]},\qquad
 Z_e(x)=
 \max_{l\in B}\sum_{f\in u\leadsto l}a_f(x)
 -
 \max_{l\in A}\sum_{f\in u\leadsto l}a_f(x),
 \tag{10}
$$
where $\ell_e^*$ denotes actual length after extension and brackets mean clipping. Indeed at $u$ the quantities $d_*(u,l)-r_l(x)$ equal twice these path sums plus a term independent of $l$: moving the root across one internal edge changes the common term but not this property, by the reverse-score rule. Along $e$ the two maxima in (9) have slopes $-1$ and $+1$. Their balancing point, clipped to the interval, gives the projection: moving off the edge in either component increases the distances to all leaves on the opposite side by the distance moved from the endpoint. Equivalently, the restriction to the edge is minimized at the projection since (9) is convex on every tree path. Formula (10) works rooted at any internal vertex, regardless of the original root.

For an auxiliary vertex $u$, $g(u)$ is its nominal host vertex (the pre-extension position for a leaf). Indeed each $a_e(u)$ is its nominal projection coordinate, so in (9) the residuals at that point are all equal, with a balancing pair on opposite sides, using the extended portion at a leaf. This also follows from (10). Each $a_f$ is $(2A_0T+L)$-Lipschitz for $\delta$. By (10) and summing coordinate differences for tree distance, the map $g$ is $U_0$-Lipschitz for $\delta$ with
$$
 U_0=10 k^2 A_0 T .
 \tag{11}
$$

## 6. Gap estimates and available perturbations

Let $e=uv$ be long, with $u$ internal, and suppose $\rho_e(y)-\rho_e(x)\ge10^4D$. Let $P$ be the maximum of the $b_f(x)$ over the edges on the $u$-side oriented away from $u$, and $Q'$ the maximum of the $b_f(y)$ on the $v$-side oriented away from $v$, using zero for the empty maximum. Put $b=b_e(y)-b_e(x)\ge0$. Every score on the $v$-side at $x$, taken away from $v$, is zero; both its unperturbed value and its noise vanish by §2 and (7). Similarly on the $u$-side at $y$. Hence by (6)
$$
 \delta(x,y)\le\max\{P,Q',b\}.
$$
In (10) the maximum on the $u$-side at $x$ is at least $A_0P-kL\delta(x,y)$ by extending the appropriate edge to a leaf and using that the perturbations vanish at $y$. The analogous lower bound on the $v$-side at $y$, for paths starting at $v$, is $A_0Q'-kL\delta(x,y)$ (zero if $v$ is a leaf). Thus
$$
 Z_e(y)-Z_e(x)
 \ \ge\ A_0(b+P+Q')-(2k+1)L\delta(x,y)
 \ \ge\ (A_0/2)(b+P+Q').
 \tag{12}
$$
Apply this also with $x$ replaced by $u$ and with $y$ replaced by $v$. We have $Z_e(u)=0$ and $Z_e(v)=\ell_e$ by the scores of the auxiliary vertices, even before clipping. Consequently
$$
 Z_e(y)\ge(A_0/2)b_e(y),\qquad
 \ell_e-Z_e(x)\ge(A_0/2)(L_e-b_e(x)).
$$
Together with (12) and $\ell_e^*\ge\ell_e$ these show the projected coordinate gap **after clipping** is at least $A_0b/2$. In particular
$$
 \rho_e(y)\ge10^4D\quad\Longrightarrow\quad
 \operatorname{proj}_e g(y)\ge(A_0/2)b_e(y)>0
 \tag{13}
$$
when $e$ is oriented from its internal endpoint $u$ and projection is measured from $u$.

If $d(x,y)>\Delta D$, then (3) gives some edge with $\rho_e$ gap greater than $10^8 k^3D$. It is long; orient from an internal endpoint and exchange points if necessary. The $T R_e$ term alone gives $b\ge T(10^8 k^3-20)$ by (2), since the profiles have the same direction. Thus
$$
 d(x,y)>\Delta D\quad\Longrightarrow\quad d_*(g(x),g(y))>100 U_0 .
 \tag{14}
$$

We next show that if $g(x)$ lies on edge $g_0$, endpoints allowed, then
$$
 \delta(x,Y_{g_0})\ \ge\ \frac{\delta(x,V(H))}{C_2},
 \qquad C_2=10(1+T+U_0).
 \tag{15}
$$
The right-hand distance is to the auxiliary vertices. To prove this take $y\in Y_{g_0}$ not auxiliary. It has a separating long edge $e=uv$ as in (7); $u$ is internal since there is an edge $g_0$ on its side. The $e$-coordinate of $g(x)$ is zero. By (11) and (13),
$$
 \rho_e(x)<10^4D,\qquad b_e(y)\le (2U_0/A_0)\delta(x,y).
$$
Hence $b_e(x)$ is at most $(2T+2U_0/A_0)\delta(x,y)$. Every $b_f$ on the $u$-side at $y$ equals its value at $u$; those at $x$ differ from these by at most $2T\delta(x,y)$. Every $b_f$ on the $v$-side at $x$ equals its value at $u$ since $m_e-\rho_e(x)>10D$. Apply (6) to the pair $x,u$. This proves $\delta(x,u)\le C_2\delta(x,y)$, giving (15). Note that (15) holds for **every** choice of the random coefficients realizing that edge location.

## 7. Anti-concentration in the reconstructed tree

For each $x$, select a maximizing pair in (9) and one edge on its path containing $g(x)$; ties are resolved arbitrarily using the combinatorial path, also for zero-length edges. Assign the vertex to this edge. For fixed pair and assigned edge $e$, the distance along $e$ to the point is an affine expression in the scores, using the balance equation
$$
 d_*(l,g(x))=\tfrac12(d_*(l,l')+r_l(x)-r_{l'}(x)).
$$
Exactly one of the two root paths to $l,l'$ uses $e$. Thus $\psi_e(x)$ has coefficient $+1$ or $-1$ in this affine expression. The event requires the **unclipped** expression to give the location, including if at an endpoint. This last fact avoids an atom problem with using (10) alone.

For each dyadic $R$ of (5) use weights $w_R(z)=\sum_{a:z_a=z,\ R\le h_a<2R}p_a$. As in L§7 compute the maximum $K'$ of $Q$ and the ratios $(R/t)\sum_{z\in B_\delta(x,t)}w_R(z)$ for $t\ge R$. By (5) we have $K'\le P_* K$. We claim that the coefficients in (8) can be chosen in expected polynomial time so that, for every $R$ and each edge, the assigned points in any half-open bin of width $R$ (grid starting at its initial endpoint, including a final bin for the last endpoint as needed) have weight at most $P_*K$.

Fix a leaf pair and assigned edge $e$. Consider an ordered tuple of distinct vertices, with a common bin requested. At each point $x$ after the first let $a$ be its distance in $\delta$ to predecessors **and all auxiliary vertices**. The conditional-factor argument of L§7 now uses
$$
 \min\{1,40MC_2 R/a\}
$$
with one at $a=0$. Indeed, for a nontrivial factor take $a/2\le U<a$ dyadic and a cell padding $x$ there. If $\delta(x,Y_e)<a/C_2$ the assignment is impossible by (15), regardless of coefficients. Otherwise the private coefficient in (8) has multiplier at least $U/(8MC_2)$ at $x$ and zero at earlier points. These coefficients are distinct and can be exposed in order after fixing all others. For the given pair the affine expressions at earlier points do not depend on later private coefficients. We only need the affine expressions to hit a common bin (in each fixed combinatorial pair and assigned edge, orient distances from the same endpoint); we **do not condition** on the maximizing pairs or edge assignments themselves. The bin for the first expression is fixed once its value is known, and the grid probability for each subsequent one is at most $1/m'+8MC_2R/U\le40MC_2R/a$, where $m'$ is the same grid denominator as in (L17) for $n'$. This proves the product bound.

For completeness let $C_3=1000(k+2)MC_2 K'\lceil\log_2(2n')\rceil$. The sum of the factors with weight $w_R$ over the next vertex after $i\ge1$ predecessors is at most $iC_3$ by (5) with the observable $K'$, using the radius-$R$ balls and dyadic annuli at the $i+k+1$ centers. For tuples of length $l=32\lceil\log_2(2(k+1)n')\rceil$ the expected product weight in common bins for this assignment is at most $Qn'C_3^{l-1}(l-1)!$. A bin with at least $4lC_3$ weight in the assignment contributes at least $(2lC_3)^l$ by successive choices, since single vertices weigh at most $Q$. Markov's inequality summed over scales, pairs and edges gives failure probability less than $1/2$. Check the assignments and resample until successful. Summing over the pairs proves the claim.

## 8. Routing on a fixed topology

Use temporary bins of width $4U_0$ on each actual host edge in the chosen root orientation. Put original graph vertices in the bins according to their assignments. For ordering purposes, internal auxiliary vertices are instead kept as fixed junctions; their locations are exactly the corresponding nominal junctions. Auxiliary leaves need not be in the final layout.

Within a nonempty bin $S$, all original vertices have pairwise graph distances at most $\Delta D$ by (14). Choose an anchor within $70D$ of one such vertex, so all are within $2\Delta D$ of this anchor. Use the forest in its ball. As in L§7, any ancestor label of a bin vertex has its own $z_a$ within tree distance at most $2U_0R$ of $g(S)$ if $R\le h_a<2R$, by (11). On each of the $k$ edges this neighborhood is covered by $O(1+U_0)$ bins of the width $R$ used in §7: it lies within distance $6U_0 R$ of one fixed position in $g(S)$. Thus the total weight of such ancestors is at most $P_*K$, summing also over $R$. Choose a minimizing listed tree. Additional connections to the anchor for components rooted at the boundary of the ball are paid for by disjoint used forest paths of length at least $98\Delta D$, as in L§7. Order $S$ by first visits on a doubled spanning-tree tour in this connected subgraph. Its total cost in graph distances is at most $P_*K$.

Along each host edge concatenate these bin orders starting from its initial junction and ending at its other junction if internal. Give each consecutive gap its graph distance. A terminal edge ends at its last original vertex if any, adding an unused positive continuation if necessary. Thus all internal junctions use distinct auxiliary vertices. Each edge has positive length after routing, even if its temporary length was zero: for an empty internal edge use the graph distance between its two junctions. Tree paths now give non-contraction by the triangle inequality in the augmented graph.

Here are details bounding jumps. Along an edge between two consecutive listed positions in **different** bins, or between a junction and the next listed position, there are no assigned original vertices strictly inside a skipped entire bin. The temporary geometric gap between successive nonempty bins or a junction and the next nonempty bin is at most $12U_0$: indeed a graph path between the positions' vertices has successive image jumps at most $U_0$ and must traverse the intervening segment. A shortest graph path has no internal auxiliary vertices because all auxiliary vertices are pendant in the augmented graph. Any original vertex whose image lies strictly inside a positive-length edge is assigned to that edge. Thus an empty full bin in the intervening open edge is impossible. The same argument covers an empty internal edge between junctions, and arbitrary endpoint ties do not affect the bound. It follows from (14) that each such transition costs at most $\Delta D$.

Finally for endpoints of a graph edge the temporary tree distance is at most $U_0$. On the combinatorial path between their assigned positions each traversed host edge contributes a geometric segment of length at most $U_0$, including possible zero lengths. Along one such segment at most a constant number of ordered bins is crossed, allowing the full orders of the two boundary bins since ordering inside a bin can change. This remains true for points assigned to incident edges at the same junction. There are at most $k$ host edges and all transitions cost at most $\Delta D$. Hence the routed distance is at most $P_*K\le P_* D$ on each original graph edge. The edge bound implies the global expansion bound.

The verified computations and rational-bit analysis of L§8 apply, with polynomially many variables for each fixed host. All extra searches, perturbed scores and maximizations above take polynomial resources; one can measure each finished layout directly. Taking the best output over all successful guesses, including the line fallback, proves the theorem.
