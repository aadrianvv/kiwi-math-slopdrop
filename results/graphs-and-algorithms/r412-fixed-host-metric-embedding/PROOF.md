# A polylogarithmic approximation into every fixed one-dimensional topology

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r412.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed. This note uses the [line algorithm](POLYLOG.md) and its [fixed-tree extension](TREE-HOST.md), denoted L and T respectively. In particular L§5, L§6 and L§8 give the localized metric construction, its load estimates and the adaptive polynomial search. We specify the changes in their inputs and prove the needed estimates below.

**Theorem.** Fix a finite connected graph $H_0$ with at least one edge. For an $n$-vertex connected unweighted graph $G$, $n\ge2$, let $c$ be the infimum of the multiplicative distortions of embeddings of its vertex metric into subdivisions of $H_0$, with freely chosen positive edge lengths. There is a randomized algorithm of expected polynomial running time returning a noncontracting embedding into such a subdivision with distortion
$$
 c\,\log^{O_{H_0}(1)}(2n).
$$
Constants and the polynomial running-time exponent may depend on $H_0$. In particular this is **not** a host-parameter FPT bound. This does not apply to weighted source graphs. Allowing zero target lengths in the infimum makes no difference, by small positive perturbation on a finite witness.

Compare [Carpenter, Fomin, Lokshtanov, Saurabh and Sidiropoulos, *Algorithms for low-distortion embeddings into arbitrary 1-dimensional spaces*, Theorems 5.12 and 6.1](https://arxiv.org/pdf/1712.06747#page=2), who already obtain polynomial-in-optimum distortion in host-FPT time and exact decision with both distortion and host as parameters. Their variable-length subdivision host is the one considered here. The proposed improvement is the polylogarithmic **approximation factor** for each fixed host.

The issue in extending T is that one cannot use one system of oriented tree cuts around a cycle. We free the short cycles by a continuous fold with bounded multiplicity. The remaining graph has a system of well-separated seams. We recover which graph edges cross these seams up to a change of representatives in narrow collars, using a bounded number of vertex guesses. On the tree of lifted pieces, all nontrivial coordinates of a vertex can be stored on a single finite star. A common lift is needed for the final perturbation argument but not during the iterative construction. We prove that enforcing this consistency at the end costs only a bounded factor on all but a controlled weight of labels.

All metric graphs in intermediate constructions are viewed as unions of real intervals. The final ordering gives a finite subdivision. Write $P_*$ for a polylogarithmic factor as in L, allowing constants depending on the fixed topology.

## 1. Simplifying the short cycles

Set
$$
 h=100(1+|V(H_0)|+|E(H_0)|)^2,\quad
 b=1000(h+1)^4,\quad \Delta=10^9(b+1)^4,\quad
 F=10^{50}(h+1)^{50}.
$$
The large constants keep the geometric checks separate. We try integers $1\le D\le4n$. As in T§1 this includes $D=O(c)$ with a witness, since one can always use a line layout. Divide a witnessing noncontracting embedding by $D$. Thus graph-edge jumps are at most one, and $d_G(x,y)$ is at most $D$ times the target distance. Interpolate graph edges by shortest target paths. Keep their connected union $S$, with its intrinsic metric. The inverse inequality still holds, since target distances only increase. Apart from the case of a segment within one open edge, handled by L, this union meets each base edge in at most two intervals: each used portion attaches to an endpoint. We can try all such combinatorial types. Unused portions can later be assigned arbitrarily large lengths so they give no shorter paths.

For each edge of $S$ measure the spread in $G$ of the set of original vertices whose images are within one of a point of that edge, including endpoints. Every point of $S$ has such a vertex. There are fewer than $h$ such edges, so for some $l\in\{1,F,\ldots,F^h\}$ every edge has spread either at most $lD$ or greater than $FlD$; call them short and long respectively. We try the choices, not the actual spreads. All graph samples within one of the same connected component of the short-edge subgraph have pairwise distances at most $3hlD$, by chaining through samples at its vertices. Include isolated vertices as components.

Take a minimum total length spanning tree inside each short component. For each discarded short edge of length $a$ from $u$ to $v$, the path in the retained tree between $u,v$ has length at most $ha$, by the exchange property. Cut the discarded edge, keeping a new pendant stub of length $a/2$ at $u$. Map the old interval continuously to the out-and-back excursion along the stub followed by the tree path to $v$, at constant path speed. The speed is between 1 and $h+1$, even for a loop. This changes no retained edge. It is important not simply to collapse an entire short component: its graph diameter is controlled, but its preimage might have many vertices.

Divide all the new lengths by $h+1$ so the interpolated graph map still has path length at most one per graph edge. Call this new map $t$. It covers the new target. Each new edge is covered by pieces of at most $O(h)$ old edges, with inverse slopes at most $h+1$ and at most two traversals per old edge on that piece. In particular a segment of length at most two in one new edge has preimage covered by $O(h)$ old segments of length at most $2(h+1)$, with the same conclusion at a vertex using at most $O(h^2)$ segments over its incident edges. Original vertices on any such old segment can be joined in parameter order at graph cost at most $2(h+1)D$.

We use the scales
$$
 D_0=10^6 h^2 lD,\qquad J=10^8\Delta D_0 .
 \tag{1}
$$
The short forests may be given the extra stubs. A path of length at most ten in the scaled target cannot cross an entire long edge: its old length is at least $FlD/D-2$ by the spread condition and inverse inequality. Thus any two original vertices whose $t$-values have distance at most ten are within graph distance $D_0/10$. Indeed they are on one long segment at old separation at most $10(h+1)$ or they are in, or within that old distance of, one short component. Use the preceding bound for that component and the original inverse inequality. This argument also covers points on folded stubs.

## 2. Markers and graph tags

On each long edge choose, in traversal order, five marked positions separated in **graph** distance and far from its ends. The second and fourth will be new degree-two vertices. The other three are the seams, one inside each resulting long edge. We give details of the choices and of their recovery.

Work before the fold and scaling on this long edge. Fix a sample within one of each endpoint. Choose for each position a sample at distance at most one in the original target. The graph distance of this sample to the first endpoint sample starts at zero and somewhere exceeds $FlD/2$ by the spread. On a mesh of step at most one, including a position of such excess and its sample, consecutive distances change by at most $3D$. We may consequently take five successive first passages, separated by at least $10^4J$ in that distance and avoiding within $10^4J$ of both endpoint samples' distance values. For example take five from ten levels spaced by $10^5J$ starting at $10^5J$, excluding those within $2\cdot10^4J$ of the second endpoint value. The constants in (1) and the choice of $F$ allow this. The samples then lie on the same open edge since paths from outside it would pass an endpoint. Take their actual image positions as marks, which remain in order. Their graph distances from one another and from the endpoint samples exceed $1000J$. A graph path of length less than $500J$ starting at a mark sample cannot reach a different open edge in its original interpolation: it would pass an endpoint, hence come within $2D$ of its sample. This also gives separation from the marks of every other long edge.

Call the resulting finite target graph $K_0$, with long edges now the three pieces from each originally long edge. It has fewer than $h$ vertices and edges each. Each new long edge has its own interior seam. Cutting at all seams gives tree pieces, with the central short trees called clusters, including the isolated new degree-two vertices. In other words the incidence graph $B_0$ has the clusters as vertices, one edge for each long edge of $K_0$, and no loops or parallel edges. This is why we used three long pieces per original long edge, even for an edge whose endpoints are in the same cluster. Every endpoint of a long edge is far from its seam. The scaled distances along a long edge from the seam to either end exceed ten by the original inverse inequality. All estimates for short target paths above still hold after this subdivision.

If needed, insert a degree-two vertex in a single-edge target. Add auxiliary graph vertices for all vertices of $K_0$ and attach each by one unit edge to a guessed representative as in T§1. Use the marks themselves for the new subdivision vertices, a sample within one before rescaling for previous target vertices, and a sample near a preimage for each stub tip or extra subdivision point. Place each auxiliary vertex at its own target point and interpolate the new edges with length at most one. Write $X,n',d$ for the augmented graph's vertices, size and distance. The bound
$$
 d_H(t_x,t_y)\le 5\quad\Longrightarrow\quad d(x,y)\le D_0
 \tag{2}
$$
holds on $X$, where $d_H$ now denotes scaled target distance. This follows by moving to the representatives and using the preceding ten-unit bound. The long-edge collar separation estimates, with room to spare, still hold; no auxiliary point is near a seam. All vertices and auxiliary vertices are guessed or added in polynomial time for fixed host, without guessing any real positions.

For each seam guess its original sample $a$ and a second original vertex $a^+$ on the positive side (choose the orientation per edge) with graph distance between $1000D$ and $1010D$ from $a$. Such a vertex is available by the same mesh argument toward the next marked point or endpoint. The witness orientation in the collar can now be determined outside a small error region. For $d(x,a)\le100D$, assign a positive sign if $d(x,a^+)<d(a,a^+)$ and a negative sign otherwise. For $10D<d(x,a)\le100D$ this is the actual side: graph geodesics among these three vertices stay in the original open edge in their interpolation. A point on the negative side forces the path to $a^+$ to pass the seam, hence come within $D$ of $a$, giving the strict opposite inequality by the triangle inequality. On the positive side the image cannot be past $a^+$, since the path from $a$ to $x$ would come within $D$ of $a^+$. The path from $a$ to $a^+$ therefore passes the position of $x$, coming within $D$ of it and giving the strict indicated inequality.

Flag a graph edge as crossing a given seam, with direction, if both ends are in its $100D$ ball with opposite assigned signs. Unflagged graph edges require their endpoint tags to be equal; a flagged edge prescribes the two adjacent cluster tags in the indicated order. Propagate the equalities on the graph and check consistency, trying a common tag for the whole graph if no edge is flagged. These tests include the true tags modified by the sign decisions in the $10D$ balls. In fact any actual crossing has its endpoints within $D$ of the seam sample (the only part mapped to this seam is the original long edge); changing any sign in the smaller ball affects only edges with both endpoints in the tested ball. On the rest of the graph the position relative to the cuts specifies a unique cluster. Require every auxiliary vertex to be tagged at its own cluster. Hence no exponentially many independent side guesses are used.

## 3. The lifted local data

Unroll $B_0$ to its covering tree: its nodes are the reduced edge walks from one initial node, with immediate reversals cancelled. Replace each node by its short tree and each link by its corresponding long edge. We get a tree $\mathcal T$, not necessarily finite. A star means one short tree together with its incident closed long edges. Each such star uses each base edge at most once. A lift of a graph vertex $x$ is specified by a node over its tag. Unflagged graph edges lift at a common node and flagged edges across the prescribed link. The target point of a lifted vertex lies in the corresponding star. Lifted graph edges have continuous witness paths connecting the specified lifts: away from the collars the paths lie on the uncut piece, and in a collar use the common long edge, with the new sign choices specifying only which of its ends indexes each graph vertex. In particular all the lifted graph paths have the same bounds on lengths of their images as downstairs.

We justify the following local properties for the good guess. They involve the lifted graph metric $\widehat d$, that is, lengths of walks of lifted graph edges.

1. Two lifts whose target points in $\mathcal T$ have distance at most five have $\widehat d\le D_0$. In fact a shortest graph path downstairs has length at most $D_0$ by (2). Its image together with the projected target connector of length at most five cannot visit two distinct seams: each visited seam has sample within $O(D_0)$ of the graph path by (2), using an endpoint of the connector or a graph-edge endpoint. The samples are separated by more than $500J$. A closed walk visiting at most one seam lifts closed, since the uncut pieces are trees and the one seam joins *different* pieces. Thus the short graph path ends at the required lift. The same separation shows that any graph ball of radius $1000\Delta D_0$ meets flags of at most one seam, and all its vertices can be lifted consistently: a closed walk there uses at most that link type. If there are two tags in such a ball, the whole ball is in the interior collar of one long edge, far from both ends. Indeed it lies within $2001\Delta D_0+100D$ in graph distance of a seam sample, so all its images remain in the original open edge, also far from the inserted subdivision marks.
2. For a lifted target edge $e=uv$, its support consists of the graph vertices tagged at its incident cluster nodes (one node for a short edge). For every point of this target edge there is a lifted graph vertex within one in target distance in its support. To see this, the interpolated image covers the edge, and each graph-edge interpolation has length at most one. In the interior of the edge away from its endpoints this gives a sample in the proper piece or in the seam collar. Within one of an endpoint one may use the endpoint itself. Equivalently choose successive samples along the edge at mesh at most one with the indicated lifts. By part 1 each successive pair, including the end vertices, can be joined in the lifted graph. Hence $u,v$ are connected, and likewise every vertex of a star to its center tree, by sampling from its position toward an endpoint in that tree. These constructions stay within one additional cluster step of that star, since a graph path of length $\le D_0$ can use flags of at most one seam type.
3. A shortest lifted graph path $P_e$ from $u$ to $v$ stays in the support. It cannot visit a graph vertex near a foreign seam (one not on $e$) on the way. Indeed an excursion in the target tree from the segment $e$ to that seam collar and back passes its attachment vertex twice, and the bracketing graph vertices are within one in target distance of the same lifted vertex. Their shortest-path separation is at most $D_0$ by part 1. Yet reaching the collar from the attachment vertex requires much more than $D_0$: the endpoint and seam representatives have graph separation greater than $500J$ and one-unit witnesses near each endpoint are within $D_0$ of it. This argument applies already to visits within $2002\Delta D_0+100D$ graph distance of the foreign seam sample, by the same collar separation. In particular one cannot leave the support by a flagged edge. More generally to compute distances from a supported vertex to the two endpoints it suffices to use the support and all nodes up to two links beyond it. Indeed the tree segment from the given position to either endpoint lies in an incident star of an endpoint cluster. Any visit outside the two-step enlargement would cross a further seam, giving the same prohibited excursion from that segment. This proves the required finite computation by breadth-first search, even if the full lift is infinite.

For clarity about part 3, the attachment in an excursion to a seam on another edge is a vertex on the tree segment, not a point on the seam. If travel to that seam uses several edges, it already passes one of that seam's own endpoints on the way out and back. The same proof uses these two endpoint passages. A flag is always within $100D$ of its seam sample, so excursions in the **tag graph** imply the tested proximity even if the actual interpolated image stops short of crossing the cut.

Use (T2) with these computed distances and $D_0$ replacing $D$. These functions are needed only on the support, where they are ordinary finite arrays on base vertices; write $X_e$ for this domain. Off the support in the lift extend $\rho_e,R_e$ by the endpoint values on the respective side of the edge. The following are the properties used:

* The projection of a lifted witness point to $e$ is at the appropriate endpoint off the support. On the support the order and side rules of T§1 hold. In fact a shortest lifted graph path meeting a target position has a graph vertex within $D_0$ of its corresponding lifted graph vertex, by part 1. The proof of T§1 therefore works with its $5D_0$ allowance. In particular an endpoint projection forces $\rho_e$ within $5D_0$ of that endpoint. For $e=uv$ oriented from the cluster of a supported point $x$ along a long edge, one also has
$$
 m_e-\rho_e(x)>100\Delta D_0,\qquad m_e>500\Delta D_0.
 \tag{3}
$$
Indeed $v$ is beyond the seam and the seam is far from both endpoint samples. If the projection is interior, the lifted position is on $e$ and is within $5D_0$ in graph distance of $P_e$ by part 1, so $m_e-\rho_e(x)$ is at least $\widehat d(x,v)-10D_0$. Any path to $v$ must pass the seam (coming within $D_0$ of its sample) unless $x$ is already in the sign-modified collar, in which case the sample itself is near $x$. In either case the separation suffices. The endpoint alternative uses the $u$-side value. A short edge has $m_e\le D_0$ by the bound on its short component: the representatives can be joined by a short graph path, which lifts within the cluster since the cluster is far from all seams.
* For every pair of graph lifts, let the connecting chart consist of the stars of all nodes on the intervening reduced link path. For a pair with chart of at most $b$ edges,
$$
 d(x,y)\le50 bD_0+\sum_{e\text{ in chart}}
             |\rho_e(\widehat x)-\rho_e(\widehat y)|.
 \tag{4}
$$
Use the proof of (T3), splitting the target path at its intervening vertices and using the $P_e$'s. In particular every graph vertex is within $5D_0$ of the projection of some $P_e$.
* The side rules also hold on every connecting chart: if $\rho_e(x)>10D_0$ measured from $u$, the coordinates on every edge of its $u$-side are the endpoint values toward $u$. For $R_g$ this is literal equality, for $\rho_g$ it means within $5D_0$ of that endpoint. The analogous statement holds for reversed orientations. For vertices in a ball as in part 1 meeting two tags, the long edge joining the two tags is the only possible nonconstant projection, and both ends of this edge have $\rho$-distance greater than $100\Delta D_0$ from all the ball vertices. This follows by the interior argument for (3) at both ends. In particular on a lifted graph edge all the nonconstant projections are in the common support; there are at most $h$.

The data concerning distances, order of coarse indices, coverage, constant side values of $R_g$, and the tag and ball conditions are checked where used. No test of the true $t$ is required. Details on unsuccessful guesses are in §9.

## 4. Finite metrics from local coordinates

Here is the convention for any family of pseudometrics $\eta_e$ on $X_e$, the same at each translate. On a connecting chart evaluate each metric by substituting the corresponding endpoint for a vertex off its support. On the lift sum these distances over the edges of the chart; all further edges contribute zero. This is a pseudometric since each summand on the full tree of lifts is the pullback under the endpoint substitution. It is invariant under cover translations. Minimize over lifts of one endpoint with the other fixed to get a pseudometric on $X$, denoted $\mathcal Q(\eta)$. The triangle inequality follows by choosing the same lift at the intermediate point, using transitivity on copies of each tag.

Only reduced link paths of length at most $4h+10$ need be considered. Indeed, keeping the first and last links, if two interior links have the same directed base label, remove the portion between their occurrences, identifying those links. The new reduced path has the same end stars and the same transitions at the splice. On each internal node of the path, short-tree contributions depend just on the entering and leaving links; long edges strictly between the end stars contribute their full endpoint distances, and off-path long edges there contribute zero. Thus no coordinate sum increases. Repeat until no directed interior label repeats. The same reduction works simultaneously for any number of such sums and their maximum. In particular the charts used have at most $b$ edges and for fixed host their base types can all be enumerated. For paths of zero or one link count each chart edge just once.

Take labels as in T§2 in the augmented graph, using the projected geodesics with the anchor spacing of T§2 at unit $D_0$, and balls of radius $100\Delta D_0$. We use the list of L§1, with $W$ its stretch bound. For any graph ball of radius $300\Delta D_0$, the number of these anchors in it is at most $100 b\Delta$: on each path and for each of its at most two tags, two such anchors have lifted distance at most $600\Delta D_0$. Indeed a shortest graph path between them uses at most one seam type by separation, so has equal starting and ending tag in the same sheet. Use the geodesic spacing and sum. In particular each vertex is a label vertex with total weight between 1 and $Q=100b\Delta$. Each auxiliary vertex is checked to have its own intended tag. A label $a$ has its forest descendant set $F_a$ and weight $p_a$ as in T. Lift each ball consistently as in §3. If it meets two tags, only its joining edge has a varying coordinate. Otherwise all varying coordinates belong to the one star. Thus in each lifted ball at most **one copy of any one base edge** can have a varying coordinate. For any such edge $e$, the whole ball projects into $X_e$. The $\rho_e$ span on it is at most $200\Delta D_0$ by the paths through its center.

In the witness, every target point is in the interpolated images of descendant trees of total weight at most
$$
 K/(100 b),\qquad K=10^{14}(b+1)^8\Delta^2 W D_0 .
$$
This is the path-union bound of T§2. For the details, take the vertices mapping within one of the chosen point. They have graph diameter $\le D_0$ by (2), so contributing anchors are in a ball of radius $300\Delta D_0$. In each anchor ball these vertices can be joined to the anchor at cost at most $10^5(b+1)^2\Delta D_0$: the unit target ball is covered by at most $O(h)$ edge segments of length at most two (one at each end and possibly a central interval). Each such segment pulls back to at most $O(h^2)$ original segments as in §1; explicitly one may take $4h^2$ per segment, splitting off endpoints. Connect in order on each original segment and add one connection per group and per auxiliary vertex to the anchor. The tree list then bounds the expected union of paths to these fixed terminals as in T§2. Any contributing descendant contains one of them by interpolation. The same bound works for total label-vertex weight within target distance one.

## 5. Clock rounding and the cost of changing lifts

Use L§§2, 5, 6, 8 with the changes in T§§2–3, $b$ in place of $k$, $D_0$ in place of $D$, and $C_0=10^6\Delta$. We detail the further changes needed here.

The base pseudometrics $\sigma_j$ and $\chi_{j;i,y}$ live on $X$ as in T. In the witness use capped scaled distance in the finite metric graph $K_0$, and for $\chi$ collapse the complement of the specified open ball before scaling and capping. The first-failure proof of (L6) still applies: radial distance capped at the smaller scale is constant on each earlier collapsed set. The base volume and diameter budgets of (L2), (L4) follow by the preceding load estimate. Specifically, a ball of radius $2s_i$ has length at most $12h s_i$ and is covered by $O(h s_i)$ unit balls, by the edge-segment description. The total length of $K_0$ is at most $(n')^2\le s_0$ since it is covered by the graph-edge images. The interpolated image of each $F_a$ is connected, so its diameter after collapse is bounded by its length inside the open ball: join by a simple path inside that finite union of arcs. Integrate the load estimate.

Use one directional pseudometric $\sigma_{j,e}$ per edge on $X_e$. Require it to be bounded by one and by $1/s_j$ on paired graph edges in that support. Require, for every pair and every reduced path up to the cutoff in §4,
$$
 \sigma_j(x,y)\le
       \sum_{e\text{ in chart}}\sigma_{j,e}(\widehat x,\widehat y)
 \tag{5}
$$
with endpoint substitution as above. We do **not** require $\sigma_{j,e}\le\sigma_j$. The witness uses capped scaled distance of the projected coordinates in the lifted tree for this edge. The lifted tree distance dominates the base distance, proving (5). Use the endpoint and side equalities of T§2 throughout these charts, with the same substitution convention. In particular when the coarse projection on $e$ is more than $10D_0$ from $u$, every $\sigma_{j,g}$-distance to the endpoint toward $u$ on the $u$-side is zero. The analogous $R_g$ equalities are checked. Use the order inequalities and signed profiles of T on $X_e$, with the anchors of $P_e$; take oscillations on $F_a\cap X_e$ in the budget, with empty or single intersections costing zero. These projected intervals are covered along the corresponding target edge by the interpolated label images, proving the budget in the witness. This follows by lifting the entire ball as in §4; in a two-tag ball all other projections are constant.

For each edge individually form the two nets and deleted-threshold profiles of T§3. Write $\eta_{j,e}$ for the pseudometric on $X_e$ given by the maximum of the individual absolute profile differences and the two normalized sum differences on this edge. For the additional localization and metric at level $j$ in L§5 use $\pi_j=\mathcal Q(\eta_j)/b$. This normalization keeps graph-edge jumps at most one. Indeed the actual one-step lifts use at most $b$ coordinates with individual jumps at most one. In the two-tag case on a paired edge, the forced side conditions and the large seam gaps make all but the joining edge constant.

To account for this division use the following specific parameters:
$$
 \alpha=1/(100M),\quad \lambda=\alpha/(10^5 b),\quad
 v_j=s_j\lambda/(1000 b^2),\quad u_j=v_j/(100M),
 \quad p_j=u_j/(8M),\quad q_j=v_j/(8M),\quad
 \theta=\lambda/(1000 b^2 M).
$$
The fine and coarse net parameters are $\lambda/(10b)$ and $1000\lambda$. The ratios required in L§5 hold since $M=4096(b+1)^2\lceil\log_2(2n')\rceil$. The label diameter and spacing checks above give the net estimates of T§3 within each $X_e$.

Use a suppression set $Z_j$ consisting of $z$ for which there exist a vertex $w$ and a reduced path from the tag of $z$ to the tag of $w$, up to the §4 cutoff, with
$$
 \sum_e\sigma_{j,e}(\widehat z,\widehat w)\le\lambda ,
 \qquad
 \text{either }w\text{ is auxiliary or some }
 |\rho_e(\widehat z)-\rho_e(\widehat w)|\ge10^4D_0 .
 \tag{6}
$$
In particular $\sigma_j(z,y)\ge\alpha/2$ for such a $z$ implies $\pi_j(z,y)\ge4v_j$. To check this, fix a lift of $z$. On **each** comparison path to $y$, (5) gives a lifted edge $g$ with directional distance at least $\alpha/(2b)$. If $g$ is not active at $\widehat z$, that projection of $\widehat z$ is an endpoint. Otherwise $g$ belongs to the star of $\widehat z$ and is also available on the path in (6), with the same copy at the start. On that path, as in T§3, $\widehat z$ is within $\lambda$ in the $g$-metric of an endpoint, except possibly if $g$ itself has the large gap. In the latter case take two intermediate anchors near the quarter positions. If a point is off the support use the corresponding actual endpoint in all these comparisons. One anchor has $\rho_g$ gap at least $1000D_0$ from the projected $y$ and is within $\lambda$ of the projected $z$ in $\sigma_{j,g}$. Thus the same coarse profile comparison as in T§3 gives the claimed separation even after dividing by $b$. This verifies (L11) and hence (L12), without a comparison of an individual lift with small base distance.

### Quotient profiles in the density proof

Fix an edge and net at one level, with parameter $\epsilon$. Write $\gamma$ for the sum of the individual $\beta$'s divided by $C_0$, translated to be zero at the first endpoint, and $P$ for its value at the other endpoint. These are its minimum and maximum. If $P=0$, all profiles in the net are constant. Otherwise mark a label exceptional if
$$
 \operatorname{osc}_{F_a\cap X_e}\gamma>P/2.
$$
The sum of $p_a$ over such labels is at most $200K/\epsilon$. Indeed integrate the retained-level bound for each $\beta$ over its **actual** range, and sum: the weighted sum of the displayed oscillations is at most $(100K/\epsilon)P$. Thus the weight exceptional for any net, level or edge is at most $P_*K$ in total.

For $x,y\in X_e$ with $|\gamma(x)-\gamma(y)|\le P/2$, every individual profile in this net satisfies
$$
 |\beta(x)-\beta(y)|\le 2 C_0 b\,\pi_j(x,y).
 \tag{7}
$$
The same inequality holds for $\gamma$. Indeed take a minimizing path. If the active copies of $e$ at the two ends coincide, the corresponding term of the sum compares directly. Otherwise there are two contributions, comparing each point to an endpoint. If these endpoints have the same base name, use the triangle inequality. For different endpoints these contributions sum to at least $P-|\gamma(x)-\gamma(y)|\ge P/2$, and each individual range is at most $C_0 P$. Without any hypothesis on $|\gamma(x)-\gamma(y)|$, the same comparison shows that the distance between the values **modulo $P$** is at most $b\,\pi_j(x,y)$.

For the metric $\delta'$ from L§5 before radial enlargement, the proof of (L13) now applies. The bump argument is unchanged, using the quotient $\pi_j$ also for the taper. In the profile case at the first witnessing level, use the actual common ball lift. Its varying edge copies are distinct base edges, at most $b$; hence $\pi_j$-diameter at least $R$ implies an individual profile oscillation at least $R$ on some $F_a\cap X_e$, using the $C_0$ bound on varying summands. Ignore exceptional labels, already bounded in total. On the set $S=B_{\delta'}(x,3t)\cap X_e$ the $\gamma$-values lie within circular distance $6bt$ of any one of them. In $[0,P]$ split this circular neighborhood into a bounded number of intervals of length at most $P/2$ and $O(bt)$. By (7), on each part the oscillation of every individual profile in this net is at most $O(C_0bt)$. The count (L8) on that part uses only the normalized sum for **this net** and the ordered extreme $\rho_e$ values, so at most $O_H(1+t/(s_j\epsilon))$ profiles vary there. To see that a charged oscillation is covered, either $P\le 100bt$, in which case the full net ranges are at most $100 C_0 bt$ and (L8) applies to all of $S$ using this sum, or $P>100bt$. In the latter case use the uncut linear components of the circular neighborhood in $[0,P]$: different components have mutual separation greater than $P/2$, so a nonexceptional label cannot meet both. Integrating retained loads on each part as in L§6 gives $P_*Kt/R$. This proves the density estimate for $\delta'$.

### Coherent final metric

For a reduced path $\mathcal R$ between lifted points set
$$
 d_{\mathcal R}=\max\left\{
  \max_j \frac1b\sum_e\eta_{j,e}(\widehat x,\widehat y),\
  \frac1b\sum_e |R_e(\widehat x)-R_e(\widehat y)|
 \right\}.
$$
In these and subsequent formulas sums in a chart count lifted copies. Set $\delta(x,y)$ equal to the maximum of $\delta'(x,y)$ and $\min_{\mathcal R}d_{\mathcal R}$. This last minimum is taken **after** the maximum. It is a quotient pseudometric by §4, and the actual edge lifts give $\delta\le d$.

For a nonexceptional label use its common ball lift. By (7) each profile difference on this lift is bounded by $2C_0 b\,\operatorname{diam}_{\delta'}F_a$, including all levels simultaneously; the radial differences are bounded by $200\Delta$. Consequently
$$
 h_a=\max(1,\operatorname{diam}_\delta F_a)
  \le (2C_0b+200\Delta)\max(1,\operatorname{diam}_{\delta'}F_a).
$$
Enlarging the metric only shrinks the tested balls. Summing the earlier dyadic bounds for diameter classes between $R/(2C_0b+200\Delta)$ and $2R$ proves (T5) for $\delta$, using the total ball-weight bound for the lowest classes and adding the exceptional weight. The standard convention is to take dyadic $R$ and classes half open, so the earlier scales needed do not exceed $R$ when $h_a<2R$. This finishes the clock stage.

## 6. Star reconstruction

The remainder uses T§§4–7 with the following explicit conventions. Denote an edge score by $B_e$ to distinguish it from the incidence graph. Set
$$
 T_0=10 C_0 M,\qquad
 B_e(x)=T_0 R_e(x)+\sum_{j,\ \beta\text{ on }e}(\beta(x)-\beta(u)),
 \qquad L_e=B_e(v)
$$
on $X_e$ for the orientation $e=uv$, using the reversed score $L_e-B_e$ in the reverse direction. Extend by endpoints on the lift. On any one chart realizing the **coherent** minimum for $\delta$, each score difference is at most $2bT_0\delta(x,y)$ by its normalized sums. On the actual lifted graph edges the bound is $2T_0$, even if this is not the minimizing chart.

For any tested chart, if either point is auxiliary or there is a projected gap $|\rho_e(\widehat x)-\rho_e(\widehat y)|\ge10^4D_0$, then
$$
 \delta(x,y)\le\max_f |B_f(\widehat x)-B_f(\widehat y)|.
 \tag{8}
$$
This is (T6) for this particular lift. On the large-gap edge use the order; on all other edges one of the two points has the endpoint values by the side conditions. This also holds on all edges for an auxiliary point. Hence on each edge all terms change with the same weak sign, which dominates $d_{\mathcal R}$ since there are at most $b$ edges and we divide the sums by $b$. A nonzero localized bump difference requires the sum in (6) to exceed $\lambda$ (all auxiliary vertices themselves are suppressed). The fine-net argument then dominates the difference as in T§4.

For each base edge $g$ forbid all vertices outside $X_g$, all auxiliary vertices, and all vertices $y$ in its support satisfying the following test. In the star of the tag of $y$, with its unique copy of $g$, some **other** long edge $e=uv$, oriented with $g$ on the $u$-side, has $\rho_e(y)\ge10^4D_0$. Denote this set of forbidden vertices by $Y_g$. Form $\psi_g$ as in (T8), with the final $\delta$, the same $L$ partitions and independent coefficients for each base edge. It vanishes on $Y_g$ and is $L$-Lipschitz for $\delta$. Use its value on the unique active copy of $g$ at an input lift, and zero on all inactive copies. We do not assume the lifted differences of these noises equal the base differences at points using *different* copies.

Let
$$
 A=1000 b^2 L,\quad U_0=10 b^2 A T_0,\qquad
 a_g(x)=A B_g(x)+\psi_g(x)
$$
in one fixed orientation, with nominal lengths $\ell_g=A L_g$ and reverse scores $\ell_g-a_g$. Orient edges incident to genuine leaves toward the leaf. Only genuine terminal edges are extended in the actual output geometry of this step, as in T§5: choose their lengths $100b(1+\max_g\ell_g+Ln')$. We may retain degree-two vertices, with at least one internal vertex. Internal zero lengths are allowed in this temporary geometry only.

For an input point $x$ reconstruct a location $g(x)$ in the star of its tag by (T9), using a temporary extension also at every artificial leaf where this star was truncated. Here and below orient each calculation toward the relevant end of a path, negating the noise under reversal. Equivalently use (T10), the clipped difference of the two maxima of outward path sums from an internal vertex. These descriptions are identical by T§5. A one-edge chart simply balances the two exterior leaves: along the edge from $u$ to $v$ the unclipped position is $a_e(x)$; if either end is artificially prolonged backwards one shifts the origin by the length of that prolongation. This is also obtained by inserting a degree-two point and using the same two-leaf formula.

We verify that the point actually lies in the unprolonged part at all artificial ends, and that reconstruction is compatible with enlarging the chart. For a long edge $e=uv$ incident at $u$ to the tag of $x$ we have $m_e-\rho_e(x)>100\Delta D_0$. In an enlarged tree chart, the component beyond $v$ has zero scores directed away from $v$ at $x$. Moreover for any long edge on any chart and any point with $\rho_e(y)\ge10^4D_0$ from $u$, the $u$-side has zero outward scores away from $u$ at that point. Indeed any active edge there, distinct from $e$, is forbidden by $e$ in the active star, or is inactive because the tag is farther beyond $e$. The deterministic endpoint rule applies as well. The reverse statement holds for a large gap from $v$.

Here is the gap calculation including possible changes of noise copies. Take either a single star or two adjacent stars. In the two-star calculation the long edge under consideration must be the joining edge, with one point at each incident tag. Suppose $\rho_e(y)-\rho_e(x)\ge10^4D_0$ on a long edge of the chart. Let $P$ be the maximum $B_f(x)$ on the $u$-side oriented away from $u$, and $Q'$ the analogous maximum at $y$ beyond $v$, using zero for an empty side. Put $s=B_e(y)-B_e(x)\ge0$. By (8),
$$
 \delta(x,y)\le\max(P,Q',s).
$$
For the outward scores an active noise on the $u$-side at $x$ is bounded by $L\delta(x,y)$: the same noise at $y$ is zero by the forbidden-set rule or because $y$ is outside its base support. Indeed within one star each edge is a different base edge, and two adjacent stars have only the joining edge in common among their base edges since $B_0$ has no parallel links. The same holds for the other side by reversing roles. The noise of $e$ itself is evaluated on the common active copy; for an auxiliary comparison all noises at the auxiliary vertex are zero.

In particular for these applications, if $Z_e$ is the difference of maxima in (T10) before clipping,
$$
 Z_e(y)-Z_e(x)
 \ge A(s+P+Q')-(2b+1)L\delta(x,y)
 \ge (A/2)(s+P+Q').
 \tag{9}
$$
Indeed on each competing side one can extend a maximizing score edge to a leaf and lose at most $bL\delta$ from noises. This uses path sums starting at the relevant endpoint, with zero additional sum if that end is a leaf. On a star ending artificially at $v$ the same calculation with the auxiliary vertex $v$ is valid: all its perturbations vanish, and the scores are its nominal endpoint scores. There is no need for it to be tagged at $u$. Likewise if a star is the single edge, measure the unclipped coordinate from the nominal endpoint.

In particular compare $x$ to $v$. Before clipping the $e$-coordinate of $x$ is at most $\ell_e-(A/2)(L_e-B_e(x))$, strictly below $\ell_e$ by (3). No artificial prolongation is used. If the tag is a singleton leaf, only its **genuine** terminal extension can be used. Adding further branches at artificial ends cannot alter the result: outward scores there are zero, so the maxima in (T10) on old edges are unchanged, and the point was strictly short of the added parts. This proves compatibility. At every auxiliary vertex the result is its nominal vertex, as in T§5.

By comparing to each endpoint, the projection gap in (9) after clipping is at least $As/2$, just as in T§6. We will also use the individual implication, measured from an internal $u$:
$$
 \rho_e(y)\ge10^4D_0
 \quad\Longrightarrow\quad
 \operatorname{proj}_e g(y)\ge(A/2) B_e(y)>0 .
 \tag{10}
$$
For $y$ outside the support beyond $v$, its projection is the far endpoint instead. On a long edge with a true terminal end, comparisons can always be oriented from the other end; projection beyond the nominal leaf only increases the gap across the edge.

In particular, on a flagged graph edge crossing a seam, both ends reconstruct in the interior of its single long edge. Both are far in coarse coordinates from either end, so every competing score is zero and their positions along it equal its perturbed score. For an unflagged graph edge both points use one star. It follows by the coordinate formula and the actual graph-edge bounds on scores and noises that their output jump is at most $U_0$ in the temporary base metric graph. This also applies to the auxiliary edges.

## 7. Locality and private coefficients

Write $d_*$ for distance in the temporary base metric graph. We claim
$$
 d_*(g(x),g(y))\le100U_0\quad\Longrightarrow\quad d(x,y)\le\Delta D_0.
 \tag{11}
$$
Every long edge has nominal length greater than $1000U_0$ by (3) and the radial term. The reconstructed location of a point tagged at one star stays more than $100U_0$ from the far end along each of its long edges: by (3), (9) and endpoint comparison, if on that edge the remaining nominal length is at least $(A/2)T_0(100\Delta-20)$. If not on the edge the whole length intervenes along that route. Thus a path of length at most $100U_0$ between two such outputs cannot connect nonadjacent distinct tags. For equal tags it can be taken within the single star; for different tags it must run along their common long edge, as exiting through another node would require reaching the far end in one of the stars or traversing a full long edge. Here an isolated degree-two cluster counts as a node, and a genuine terminal extension offers no further shortcut. The absence of parallel links is used in this description.

Choose the corresponding chart. By (4), if $d(x,y)>\Delta D_0$ then some edge has $\rho$ gap greater than $10^8 b^3D_0$. It is long. For a single star (9) and the radial term give a projected gap greater than $100U_0$, impossible. For adjacent tags, both outputs must lie on the joining edge: if either lies off it, the other stays more than $100U_0$ away from the joining leaf at that end, contradicting the assumed short path. The same reasoning applies if this is the large-gap edge. Any other long edge in the chart is incident to one end cluster and has both outputs projecting to its near endpoint. The coarse position of the point outside that star on this edge is set to the near endpoint; hence a large gap would contradict (10) for the point inside that star. This proves (11).

We next prove the analogue of (T15). Suppose $g(x)$ belongs to an edge $g_0$ of its star (including endpoints, in the chosen combinatorial representation). Then
$$
 \delta(x,Y_{g_0})\ge \delta(x,V(K_0))/C_2,\qquad
 C_2=100 b^2(1+T_0).
 \tag{12}
$$
Here $V(K_0)$ means the auxiliary vertices. Take a nonauxiliary $y\in Y_{g_0}$ and choose a path realizing the coherent final minimum of §5. Along this path all differences of lifted scores $B_f$ are bounded by $2bT_0\delta(x,y)$.

There exists a long edge $e=uv$ separating the chosen copy of $g_0$ from $y$ in the following sense: $g_0$ lies on its $u$-side and $\rho_e(y)\ge10^4D_0$. If the tag of the chosen lift of $y$ is incident to this copy of $g_0$ (or contains it for a short edge), use its forbidden-set test. Otherwise take the first link of the route to $y$ leaving this copy's incident node or nodes. Its far side contains the tag of $y$ and (3) or endpoint substitution gives the bound. In both cases $u$ is internal, its tag occurs on the route, and all $u$-side scores at $y$ equal the endpoint values toward $u$. Thus each $u$-side $B_f(x)$ measured away from $u$ is at most $2bT_0\delta(x,y)$.

The $e$-projection of $g(x)$ is zero. If $e$ is inactive at $x$ its $B_e(x)$ is the near endpoint zero; the other side has only endpoint values. Otherwise (10) gives $\rho_e(x)<10^4D_0$, so all scores beyond $v$ at $x$ are again their endpoint values, with zero noises by the reverse forbidden-set test. Apply the difference-of-maxima formula at $x$: since the $e$-projection is zero the unclipped score is nonpositive. The competing paths on the $u$-side have at most $b$ edges, with noise terms of magnitude at most $L\delta(x,u)$ because every perturbation vanishes on every auxiliary vertex. Thus
$$
 A B_e(x)\le 2A b^2 T_0\delta(x,y)+(b+1)L\delta(x,u).
$$
The same bound trivially holds in the inactive case. Apply (8) on the prefix from $x$ to $u$. All coordinates beyond $v$ agree with their endpoint values at $u$, and all other differences have just been bounded. Absorb $(b+1)L/A<1/2$ to get (12). In particular this argument does not compare perturbations belonging to different copies of a base edge on a long route.

For every reconstructed point choose a balancing leaf pair in its finite star and an edge on that path containing the point, as in T§7. Artificial ends are not used for the location. The set of possible assignments, including the tag, is bounded in terms of $H_0$. For a fixed assignment the distance from a fixed endpoint on the assigned edge is **affine** in the scores on that path, using the balance equation from (T9), including at branch points. Its own edge perturbation has coefficient $+1$ or $-1$, since that base edge occurs just once and separates the two leaves. For a single-edge star this is immediate from the unclipped position, which is interior to the extended interval by the chosen extensions. Thus the weighted tuple argument of T§7 applies verbatim with (12): either the locus of the assignment is impossible by distance to $Y_{g_0}$, or the private coefficient at tuple distance $a$ has multiplier at least $U/(8MC_2)$ at a dyadic $a/2\le U<a$. The distance $a$ includes all auxiliary vertices. We use only the necessary affine equalities for a common bin, not conditioning on winners. Use the observable local weight bound from (T5), the maximum individual weight $Q$, and sum over the fixed finite assignment list, increasing the tuple length by a constant depending on the list if necessary. We obtain simultaneously weight at most $P_*K$ of assigned label vertices of each class $R\le h_a<2R$ in every width-$R$ bin of each edge. All endpoint conventions and tie choices may be made as in T§7.

## 8. Final routing

For a nonexceptional label $a$, any $x,y\in F_a$ satisfy
$$
 d_*(g(x),g(y))\le P_*h_a.
 \tag{13}
$$
In a one-tag ball use the actual common lift. Each individual profile difference is at most $2C_0 b h_a$ by (7), and the normalized sums obey the same bound by the comparison for $\gamma$. Radial differences are bounded by $200\Delta$, so the raw score differences there are at most $P_*h_a$. Noises on this common star differ by at most $Lh_a$. Apply the tree coordinate formula to the finite star. On a two-tag ball all vertices reconstruct in the interior of the same long edge with no competing scores, by the collar bounds and forbidden-set rule, and the same estimate follows using its common copy. No global Lipschitz assertion for $g$ in the minimized metric $\delta$ is needed.

Use bins of width $4U_0$ per oriented edge as in T§8. By (11) original vertices assigned to one bin have graph diameter at most $\Delta D_0$, and hence are within $2\Delta D_0$ of a common anchor. For each $R$ the nonexceptional ancestor labels of these vertices have positions within $P_*R$ of a fixed position of the bin by (13). The corresponding metric ball intersects each base edge in intervals of total length at most $O(P_*R)$, with at most three intervals: from the two ends and possibly one interior interval. Thus §7 bounds their weight by $P_*K$. Sum over dyadic $R$ and include the entire exceptional weight charged in §5. As in T§8 choose a minimizing tree from the list, use the local forest paths, pay any extra connection to the anchor by the disjoint paths to boundary roots, and order each bin by first visits on a doubled tour. The cost is at most $P_*K$ per bin.

A point requiring attention for a cyclic host is that a whole edge need not be traversed by paths in the input merely because both its junctions are represented. Here every internal host edge is covered by interpolating the temporary positions along the projected graph geodesic $P_e$ in its lifted chart. For a short edge this is a one-tag graph path, whose images join its two nominal endpoints inside a tree star. For a long edge the path is in the two incident tags with paired crossings of this very link, by §3; in the two-star tree chart the locations on the crossing edges agree with the single-edge formula. Every consecutive image pair is joined in that chart by a path of length at most $U_0$. The same argument covers the nominal part of a terminal edge. For visits farther along a genuine terminal extension, take a shortest graph path from the last such original vertex to the junction: in the base temporary metric graph the terminal portion is a pendant interval, necessarily traversed. In each case all graph-path interior vertices are original vertices because auxiliaries are pendant. A vertex strictly inside a positive-length host edge can only be assigned to that edge. Therefore no full bin is missed in an intervening open interval, and between consecutive occupied bins or a junction and the next occupied bin the temporary gap is at most $12U_0$, allowing endpoint bins. This also covers an empty internal edge between two junctions.

Concatenate the ordered bins along each edge, retaining auxiliary vertices as internal junctions, with graph distances as gaps, as in T§8. Use only the needed part of each terminal ray, extending unused pieces by arbitrary positive lengths. The transition cost is at most $\Delta D_0$ by (11). Even if a temporary edge has zero length, all its assigned points are in one bin; with no assigned points use the graph distance of the distinct junctions. Every path along the final metric graph between original images gives non-contraction by the graph triangle inequality. For an original graph edge the temporary positions have a path of length at most $U_0$ within one star or along the common link. Each edge segment on this path can meet only a bounded number of ordered bins, allowing their full endpoint orders, even for ties. There are at most $b$ such segments. Hence the routed expansion is at most $P_*K\le P_*D$, since $D_0/D$ depends only on $H_0$ and $W$ is polylogarithmic. To realize the result in the prescribed original topology, reinsert the cuts and unused portions with lengths larger than the entire used network length, including the gaps between a retained stub and its former opposite endpoint. This cannot shorten any used distance.

## 9. Finite checks, unsuccessful guesses and running time

All guesses have polynomially many choices for fixed $H_0$: combinatorial subgraphs, cuts, short forests, scale gaps, marked vertices, sign tests, tags and representatives. Continuous witness positions and actual host lengths are not guessed. All lift data used in the construction come from bounded neighborhoods for breadth-first search and bounded reduced paths for the quotient minima. The base LP and the adaptive path tests use polynomial-size rational data with the bounds of L§8. The true guess survives every path-test restart. Basic solutions, adaptive updates, normalized sums, clipping and private grids have polynomial bit lengths by the same analysis. A guessed type not realizing the prescribed topology is discarded.

Here are additional implementation details to avoid any reliance on a random loop terminating on an invalid guess. Reject inconsistent discrete data or undefined constructions; verify the pseudometric and edge bounds needed for calls to L§3 and the final vertex-weight bounds used in T§7. The padding routines terminate in bounded expected repetitions on any finite rational pseudometric. For the final random coefficients, one may check (12) as a necessary condition for every possible assignment in advance. The chosen star, affine scores and candidate balancing pair are explicit. To test whether a given pair and edge location can occur, allow the grid coefficients to range over $[0,1]$ and impose the linear maximizing-pair inequalities (T9) and the affine balance location on that edge, as in T§7. Use closed intervals so all ties are included. Reject if any such feasible assignment violates (12), if an artificial prolongation could be used beyond its nominal end, or if the chosen extension bound does not ensure a distinct maximizing pair. Strict prolongation can be tested by maximizing the excess. These checks pass for the true guess since the previous estimates used only coefficients in $[0,1]$. The weighted sampling bound now guarantees bounded expected trials on every guess reaching that step, using the *observed* crowd constant as in T§7. Verify any needed location, routing or topology conditions thereafter and measure the finished layout; no such check can reject the witnessing guess. The number of restarts preceding the random coefficients is capped exactly as in L§8. Taking the best measured output over successful guesses and a line fallback proves the theorem.
