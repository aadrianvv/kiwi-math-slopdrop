# The route-efficiency frontier and Poisson β-skeletons

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r249.md)

Proposed proof. The review is internal, not peer review or formal verification.

D. Aldous and J. Shun, [*Connected Spatial Networks over Random Points and a Route-Length Statistic*](https://arxiv.org/pdf/1003.3700), *Statistical Science* **25** (2010), 275–288, ask how close the β-skeleton curve is to the optimum (Introduction), and explicitly raise continuity and strict decrease (§5.3). Their statistic (5) takes an average **at each separation**, and then a supremum over separations. It is neither the maximum stretch over pairs nor the mean over all pairs. We use a stationary formulation of the infinite model of §5.3, not the finite-model convergence question (12).

Use a rate-one planar Poisson process of cities, and jointly stationary random networks joining the cities, allowing auxiliary junctions. Independent randomization is permitted. Work with connected networks of locally finite straight segments, with lengths intrinsic to allowed paths. For the optimization one can split all intersections and merge overlaps. Route lengths are infima over finite polygonal paths; §6 also explains why allowing a measurably listed countable segment system with finite polygonal routes in the same sense gives the same infimum above the Steiner threshold. Length density $L$ is the expected length in a unit square. For cities $x,y$ write
$$
r(x,y)=d_G(x,y)/|x-y|-1,
$$
where $d_G$ is route distance. Let $\rho_G(s)$ be the two-point Palm mean of $r$ at separation $s>0$, averaged over a uniform direction. Equivalently, for a window $B$ and nonnegative Borel $f$,
$$
{\mathbb E}\sum_{x\in B,\ y\ne x}r(x,y) f(|x-y|)
=|B|\int_0^\infty 2\pi s f(s)\rho_G(s)\,ds,
\tag{1}
$$
summing over ordered city pairs. Take $R(G)=\operatorname{ess\,sup}_{s>0}\rho_G(s)$, and $R_{\rm opt}(L)$ the infimum over networks of density at most $L$. This avoids version choices at null sets of distances. Equivalently one can take the infimum using an all-distance supremum over specified two-city versions: at any exceptional null set of separations add the corresponding direct edges. Almost surely there are no such Poisson pairs, and the specified insertion rule can always be extended on null configurations to connect the cities. For the explicit β-skeleton we will bound the ordinary supremum as well.

For $0<\beta<1$, the β-skeleton connects two cities if the intersection of the two open disks of radius $|x-y|/(2\beta)$ passing through them is empty of other cities. Write $L_\beta$ for its density and $R_\beta$ for its statistic, with graph routes on the cities. Our order bounds apply also to $R_\beta^{\rm junc}$, where all crossings become junctions. This distinction matters in comparing different routing conventions.

**Theorem.** As $\beta\downarrow0$,
$$
L_\beta\asymp\beta^{-3/2},\qquad
R_{\rm opt}(L_\beta)\asymp R_\beta^{\rm junc}\asymp R_\beta
     \asymp\beta^2.
\tag{2}
$$
In particular $R_{\rm opt}(L)\asymp L^{-4/3}$ as $L\to\infty$. The curve is convex, continuous and strictly decreasing on $L_{\rm ST}<L<\infty$, where $L_{\rm ST}$ is the normalized Euclidean Steiner tree constant of Aldous–Shun §5.3. The same infimum holds if translation ergodicity is required. The [companion argument](GAP.md) gives a strict factor gap for the graph routes, relative to the optimum allowing Steiner junctions. No such strict gap for junction routes, limiting ratio or formula for the full curve is asserted here.

## 1. Density and a local path estimate

If $c_\beta$ is the lens area for a unit chord, the two-point Mecke formula gives
$$
L_\beta=\pi\int_0^\infty s^2 e^{-c_\beta s^2}\,ds
=\frac{\pi^{3/2}}{4 c_\beta^{3/2}},
$$
as in Lemma 1 of Aldous–Shun. Here $c_\beta\asymp\beta$ for $\beta\le1/4$. Indeed at longitudinal position $u\in[0,1]$ the lens half-width is
$$
\sqrt{h^2+u(1-u)}-h,\qquad h=\sqrt{1-\beta^2}/(2\beta),
$$
comparable to $\beta u(1-u)$. The same integration, using that the possible translates of a length-$s$ segment hitting a fixed ball have area $O(1+s)$, shows local finiteness of the edges.

We prove the following uniform estimate. Insert endpoints $x,y$ at distance $s$, and allow up to two other fixed points, together with a Poisson process of intensity bounded by one (possibly with holes). For $0<\beta\le1/4$, there is a graph route satisfying
$$
\mathbb E r(x,y)\le C\beta^2(1+\beta s^2)^C .
\tag{3}
$$
Without the additional fixed points the bound improves to $C\beta^2(\beta s^2)$ when $\beta s^2\le1$.

The deterministic splitting step is related to worst-case spanning-ratio arguments; compare [Wang et al., *The spanning ratios of β-Skeletons*](https://www.cs.iit.edu/~xli/paper/Conf/skeleton-cccg.pdf). The key point here is that the **number of vertices on the path itself**, not the total number of cities, controls its spatial localization.

First work with any finite point set containing the endpoints. Put $p=1+\beta^2$. If the edge is absent, any third point in its lens gives a split with lengths $a,b$ and included angle at least $\pi-\arcsin\beta$, by the inscribed angle theorem. Thus, writing $u=a/(a+b)$, one has
$$
\frac{s^2}{(a+b)^2}\ge1-2\beta^2u(1-u),\qquad
u^p+(1-u)^p\le1-2\beta^2u(1-u).
$$
The second inequality follows from concavity of $t^{\beta^2}$ and its tangent at 1. As $p\le2$, it follows that $a^p+b^p\le s^p$. Both split lengths are strictly smaller than $s$. Recursing in increasing order of distance and erasing loops gives a simple path with sum of $p$th powers of edge lengths at most $s^p$. If it has $m$ edges, its length is at most $s m^\gamma$ by Hölder, with $\gamma=1-1/p\le\beta^2$.

All $m-1$ internal vertices must consequently lie in the deterministic ellipse $E_m$ with foci $x,y$ and major axis $s m^\gamma$. For $m\ge2$,
$$
|E_m|=\frac{\pi s^2}{4}m^\gamma\sqrt{m^{2\gamma}-1}
\le C\beta s^2 m^{2\gamma}\sqrt{\log m}
\le C\beta s^2\sqrt m .
\tag{4}
$$
Here $e^v-1\le v e^v$ for $v\ge0$. Let $M$ be the maximum of 1 and all $m\ge2$ such that $E_m$ contains at least $m-1$ other points of the whole configuration. Put $b=\beta s^2$. For $m\ge C_0(1+b)^2$ with $C_0$ sufficiently large, this last event requires a Poisson variable of mean at most $Cb\sqrt m$ to reach $m-3$, hence has probability at most $2^{-m}$ by the bound $(e\lambda/k)^k$ for a Poisson upper tail at $k\ge\lambda$. In particular $M<\infty$ almost surely and $\mathbb E M^2\le C(1+b)^4$. Without the two additional points and for $b\le1$, the probabilities are $O(b)$ for bounded $m\ge2$ and $O(b2^{-m})$ for all sufficiently large $m$, using threshold $m-1$.

Apply the finite construction on growing bounded restrictions of the process. Every resulting path uses only vertices in the bounded $E_M$ (including the chord if $M=1$). The finitely many candidate edges between these vertices have bounded lenses, so for a large enough restriction the path uses genuine edges of the infinite graph. Its relative excess is at most $M^\gamma-1\le\beta^2 M^\gamma\log M$. The moment bounds give (3), including the small-$b$ improvement. This proof works simultaneously for the countably many actual Poisson city pairs by Mecke.

## 2. Arbitrarily large separations

Set $S=\beta^{-1/2}$. The case $s<2S$ is covered by (3). For $s\ge2S$, divide the chord into $k=\lfloor s/S\rfloor$ equal parts of length $h=s/k\in[S,2S)$. Around each of its $k-1$ interior division points take the infinite strip of longitudinal half-width $S/4$ perpendicular to the chord. In each strip choose the point nearest the chord line in transverse distance. The strips are disjoint, and the absolute transverse offsets have tail $e^{-St}$ at $t\ge0$ by the void probability. Use the resulting waypoints in longitudinal order, together with the original endpoints.

For consecutive waypoints let $u\in[S/2,5S/2]$ be the longitudinal displacement, $v$ the transverse difference, and $D$ the chord length of this step. Then
$$
D-u\le v^2/(2u),\qquad
\mathbb E(D-u)\le C S^{-3}=C\beta^2 S,\qquad
\mathbb E(D/S)^j\le C_j
$$
for every fixed integer $j\ge1$. Condition **only** on the selected points in the one or two relevant strips. The remaining Poisson process has the homogeneous law outside the corresponding empty sub-strips and vanishes inside, by the Poisson first-point property (or directly by Mecke and the void condition). The only possible extra fixed points are the original endpoints. Hence (3) bounds the expected extra length over the step chord by
$$
C\beta^2\,\mathbb E[D(1+(D/S)^2)^C]\le C'\beta^2 S.
$$
Concatenation and $\sum u=s$ now imply $\rho_\beta(s)\le C\beta^2$ uniformly, for every $s>0$. This proof does not assume independence of the routes of consecutive steps.

## 3. A lower bound against all networks

Suppose $R(G)\le r$ with $r>0$ small. Set $t=K\sqrt r$, $D=t^{-1/2}$ and $w=tD$, taking an absolute constant $K$ large first, and $t$ small. Use order $1/t$ directions spaced at least $t$ apart in angle, under one common independent uniform rotation. For each direction tile the plane by $D$ by $w$ rectangles, with long axis in that direction. Retain all rectangles meeting the central half of a large square of side $B$. Each has area 1, and its first and last longitudinal quarters both contain a city with probability $p_0=(1-e^{-1/4})^2$.

Call a cross-quarter ordered pair bad if its route excess is greater than $t^2$. Averaged over the uniform rotation, the expected number of bad pairs per test rectangle is at most $(1/16)r/t^2$. Indeed, integrate over the two quarter rectangles in their own coordinates and apply the two-point formula and Markov's inequality, since the displacement direction becomes uniform. The displacement length has an absolutely continuous law, so the essential supremum suffices. To avoid any dependence of rectangle selection on rotation, one may take, for each direction, a fixed finite set of tile indices **before** rotation: for example all tiles meeting the concentric disk of radius $B/4$ in that rotated tiling anchored at the square center. This gives $\gtrsim B^2$ tests per direction and keeps all enlarged rectangles below inside the square when $B/D$ is large. Thus a test supplies a pair of route stretch at most $1+t^2$ with probability at least $p_0/2$ for large $K$.

Take one such route per successful test, allowing stretch $1+2t^2$ if distances are infima. Loops may be removed. Its chord has length $s\asymp D$ and unit direction $v$ within $O(t)$ of the test direction. The route lies inside a concentric rectangle of dimensions $O(D)$ by $O(w)$: it is contained in the ellipse of major axis $(1+2t^2)s$ and transverse radius $O(ts)$. For the near-parallel path principle compare [Bhore and Tóth, *On Euclidean Steiner (1+ε)-Spanners*, Lemma 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol187-stacs2021/LIPIcs.STACS.2021.13/LIPIcs.STACS.2021.13.pdf#page=4). For the oriented unit tangent $e$ along the route,
$$
\int |e-v|^2\,d\ell=2(\text{length}-s)\le4t^2s.
$$
At least $s/2$ length is therefore within $3t$ of $v$ in tangent direction. Charge that length. At any point of a segment the tangent test allows only boundedly many directions up to sign; in each direction the enlarged rectangles have bounded overlap. The reuse of length is bounded, even with arbitrary Steiner junctions. Taking expectations gives $L B^2\gtrsim B^2D/t$, that is
$$
L\gtrsim r^{-3/4}.
\tag{5}
$$
This rules out zero $R$ at any finite budget and proves (2) with the upper bounds. The β-skeleton density formula is continuous and increases to infinity as $\beta$ decreases to zero, giving the asserted large-$L$ order on the whole half-line.

## 4. A low-cost way to join independent tiles

We give details to control both the infinite model and its relation to finite optimization. Suppose the plane is tiled by squares of side $K$, using a uniform shift, and within each there is a connected finite network on its cities, possibly with Steiner junctions, of mean length at most $M K^2$. Singletons are allowed. The following construction works also in one finite window by keeping a bounded margin of grid, then clamping vertices back to the window.

Given $0<\eta<1$, first choose a square grid of mesh $g$. Join each grid point to all grid points at distance at most $m g$, where $m$ is a sufficiently large integer depending on $\eta$. The network has length density at most $C_m/g$, and any two grid points have distance at most $1+\eta$ times their Euclidean separation along it. Indeed for separation greater than $mg$, subdivide the chord into $\lceil 2\,\text{separation}/(mg)\rceil$ equal steps, and round each intermediate point to a nearest grid point. Each step is then allowed and the total relative error is $O(1/m)$.

In the intrinsic path metric of each tile network, choose a maximal $h$-separated subset of its cities. It has size at most $1+2\,\text{length}/h$: a walk traversing a spanning tree twice visits the chosen cities at successive first-visit distances at least $h$ along the walk. Link each chosen city to a nearest grid point. The extra length density is at most
$$
C_m/g+Cg(K^{-2}+2M/h).
\tag{6}
$$
Every terminal now reaches a grid point at cost at most $h+Cg$. Consequently any two cities at separation $s$ have route length at most
$$
(1+\eta)s+C(h+g).
\tag{7}
$$
To ensure both density increment and excess at all sufficiently large separations are arbitrarily small, first take $\eta$ small, then $g$ large, then $h$ large, then a distance cutoff $A\gg(h+g)/\eta$, and finally $K$ large. If needed, buy direct edges for all pairs at distances at most $a$ and all pairs crossing tile boundaries up to distance $A$. For Poisson cities, these cost at most
$$
C a^3+C A^4/K
\tag{8}
$$
per unit area by integration of pair lengths: the probability of separating a pair by a tile boundary is at most $C s/K$. The same bounds in expectation, up to a boundary term tending to zero, hold for a large square with independent uniform cities at unit average density by the two-point density bound.

## 5. The lower endpoint and finite values

Let $T_K$ be minimum Steiner length for the Poisson cities in a square of side $K$. Write $L_{\rm ST}=\lim_{K\to\infty}\mathbb E T_K/K^2$. Here are elementary details about this characterization. For $j$ cities the tree length is at most $C K\sqrt j$ by attaching to a square grid of order $\lceil\sqrt j\rceil$ subdivisions. To see the limit exists, tile a large square by squares of side $K$ with partial cells at the boundary, paying their perimeters and at most $O(K)$ per cell to connect each nonempty tree to the perimeter. The boundary cells have bounded expected cost for fixed $K$ by the same grid bound. Thus the limsup is at most $\mathbb E T_K/K^2+O(1/K)$, proving convergence. For $K=\sqrt n$ the change to exactly $n$ iid cities costs $o(n)$ in expectation: couple by a common iid sequence and use the grid bound on the $|N-n|$ unmatched cities plus a link of length $O(K)$, with $N$ Poisson of mean $n$. This is the normalized constant in Aldous–Shun.

Clipping a stationary connected network to the square and adding its perimeter connects the interior cities without increasing any within-square route length: orthogonal projection (coordinatewise clamping) onto the square is nonexpansive and sends all outside portions to the perimeter. In particular $\mathbb E T_K\le L K^2+4K$, so no smaller density than $L_{\rm ST}$ suffices.

Conversely, for any $L>L_{\rm ST}$ take independent Poisson cells with minimum Steiner trees, or measurable approximations of arbitrarily small extra mean cost. One may use finite rational auxiliary-vertex approximations to the infimum, retaining the exact cities. Use (6)–(8) with costs strictly inside the available slack, keeping $M$ bounded independently of $K$. The result has finite $R$: short pairs have their own edge, long pairs satisfy (7), and in the remaining distance band only same-cell pairs need further consideration. Their route length is at most the tree length, with uniformly bounded conditional mean for the fixed $K$ by the grid bound applied to two inserted cities and the Poisson count in that cell. This proves finiteness on the open half-line above $L_{\rm ST}$.

## 6. Convexity, strict decrease and ergodicity

Randomly selecting one of two entire stationary constructions gives the convex combination of their length densities and of their two-point mean profiles. Since the supremum is convex, the infimum frontier $R_{\rm opt}(L)$ is convex. It is finite and hence continuous on the open interval just identified. It is nonincreasing by definition, strictly positive by (5), and tends to zero by (2). Any horizontal chord would then force a constant right tail by convexity, a contradiction. This proves strict decrease.

Here is why allowing mixtures does not lower the infimum relative to translation-ergodic networks. In independent squares use independent copies of any jointly stationary construction, clipped with their perimeters as in §5. Each clipped network is finite by local finiteness. All tile selections can be made measurably in coordinates relative to that tile, for instance by greedy choices from a lexicographic list of cities. Discard any component of a clipped tile with no city before linking to the grid. The retained city sets together form a Poisson process. The density increases by at most $4/K$ and same-tile distances do not increase. Apply (6)–(8), buying all crossing pairs up to $A$. Averaged over a random grid shift, the expected excess for pairs up to $A$ is no larger than before: for each displacement the same-tile contribution is bounded by the original mean times a probability at most one, and the crossing contribution is zero. Larger separations have excess at most $2\eta$. The extra density can be arbitrarily small. Choose $K$ an integer multiple of $g$ with the coarse grid tied to the same shift. The construction is translation-ergodic: conditional on the shift the cells are iid and invariant events under translations by tile periods have probability zero or one; arbitrary translations act transitively on the uniform shift. Starting with a slightly smaller budget and using continuity proves equality of the two infima.

**Finite clipping for a countable segment list.** For $L>L_{\rm ST}$ the same optimization value results if one allows a measurable countable list of segments, with routes using finite lists of edges or subsegments and length charged on the union. Indeed, even the lower bound in §3 uses only finitely many near-shortest test paths in each large window. For §5 take the finitely many cities of a square and one city outside it (almost surely available). A finite initial part of the list connects these cities. Clipping that part and adding the square perimeter as in §5 already gives the Steiner lower bound. For §6, fix $\zeta>0$ and choose the first such finite prefix giving all within-square city pairs route lengths at most their original distances plus $\zeta$ times their Euclidean separations. This is possible since there are only finitely many pairs and each finite path is in some prefix. Here one may first permit switching at all intersections, which only improves distances at unchanged union length. The finite distances are measurable by subdivision and finite shortest paths, and decrease to the infinite-list infimum. Apply this selection to independent copies in canonical tile coordinates, then clip and add the perimeters. Discard city-free components. The cost estimate is unchanged; the same-tile mean relative excess increases by at most $\zeta$. Letting $\zeta$ decrease to zero proves the assertion, using continuity of the locally finite frontier to remove the arbitrarily small budget increase. No assertion is needed about more general random continua.
