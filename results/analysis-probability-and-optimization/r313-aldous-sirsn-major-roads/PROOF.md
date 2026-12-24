# At least two unbounded major-road components in a scale-invariant random spatial network

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r313.md)

Proposed proof. The review is internal, not peer review or formal verification.

David Aldous, [*Scale-invariant random spatial networks*](https://emis.de/ft/43138#page=38), *Electronic Journal of Probability* **19** (2014), paper 15, [doi:10.1214/EJP.v19-2920](https://doi.org/10.1214/EJP.v19-2920), **Open Problem 7**, asks if $E(\infty,1)$ almost surely has only a single unbounded connected component. This is [Open Problem 33 in the 2012 preprint](https://arxiv.org/pdf/1204.0817#page=49).

Here $E(\infty,r)=\bigcup_{0<\lambda<\infty}E(\lambda,r)$ is the coupled Poisson-sample union from §2.3, with the closed Euclidean endpoint disks removed as in (2.17). No new edges are added when routes approach each other.

**Theorem.** There is a SIRSN in the sense of §2 of the published paper, with deterministic bounded stretch, such that $E(\infty,1)$ almost surely has **at least two** unbounded connected components, in the ordinary topology of the plane. Also, from the origin added to a rate-one Poisson sample there are almost surely exactly two singly infinite geodesics, diverging immediately. Thus the unique singly-infinite geodesics property suggested at the beginning of §7 is not automatic. This last assertion is not a refutation of an implication whose premise already assumes uniqueness.

The finite geometry underlying the construction is due to A. Bikeev, A. Kupavskii and M. Turevskii, [*Tree covers of size 2 for the Euclidean plane*](https://arxiv.org/pdf/2508.16875#page=5), [SODA 2026](https://epubs.siam.org/doi/10.1137/1.9781611978971.125): bisect right isosceles triangles and color the new altitude like the hypotenuse, stopping short of the opposite vertex. Here we use two-sided random scales and half-open segments, complete each of the two trees in its own length metric, and select compatible routes. The two trees accumulate on each other. Their disjointness by itself would **not** prove anything about connected components of the major roads. We will put all the truncated routes, simultaneously, in two disjoint **closed** submeshes.

## 1. The random tilings

Use complex coordinates. Choose independent uniform $U\in[0,1)$ and $\Theta\in[0,2\pi)$, and for $j\in\mathbb Z$ set
$$
s_j=(\sqrt2)^{U+j},\qquad
L_j=(\sqrt2)^U e^{i\Theta}(1+i)^j\mathbb Z[i].
$$
The square lattices satisfy $L_{j+1}\subset L_j$ with index two; larger indices are coarser. Take nested translates $V_j=a_j+L_j$, with $a_j$ a uniform shift modulo $L_j$ at each level, conditional on $U,\Theta$. To do this start at zero index, reduce the shift to obtain all finer levels, and at each coarsening choose uniformly and independently between the two possible subcosets. This is the unique coherent uniform law: a finite list of shifts is determined by the coarsest one on the list.

In each square of the mesh $V_j$ draw the diagonal whose endpoints belong to $V_{j+1}$, obtaining the triangular mesh $\mathcal T_j$. These points alternate around a square by the index-two checkerboard rule. Each triangle has legs $s_j$ and right vertex in $V_j\setminus V_{j+1}$. Refining one level bisects each triangle from the right vertex $C$ to the midpoint $M$ of the hypotenuse $AB$. Indeed $M$ is the square center, in $V_{j-1}\setminus V_j$, and the two children have legs $s_{j-1}$ and hypotenuses $AC,BC$ joining neighboring points of $V_j$. In particular the refinements agree on shared edges.

The law is translation invariant by coherence and uniformity of the shifts, and rotation invariant by $\Theta$. Multiplying all distances by $b>0$ adds $\log_{\sqrt2} b$ to $U$; reducing to $[0,1)$ just reindexes the levels and changes the angular phase by a multiple of $\pi/4$. The new angular phase is still conditionally uniform, and the shifts still have the coherent uniform law. Color levels alternately red and blue, using an independent fair choice of the phase. Write $c_j$ for the color of level $j$. Reindexing preserves this colored law too.

Almost surely every fixed bounded set is inside some triangle, in the strong sense that the nested triangles of a point off the mesh exhaust the plane. In fact for a fixed disk of radius $R$, the probability of hitting a level-$j$ mesh line is $O(R/s_j)$ for large $j$, by uniform translation of the periodic mesh. Sum over $j\to+\infty$ and apply this to all integer-radius disks about the origin. Also a prescribed point almost surely lies on no mesh edge at any level. The same holds simultaneously for any independent countable sample. Call points off the union of all the mesh edges ordinary.

## 2. Two trees and their endpoint lifts

Color the relative interior of each leg of $\mathcal T_j$ by $c_j$, and each hypotenuse by $c_{j+1}$ since it is a coarser leg. At a vertex $z$ use $c_m$, where $m$ is the largest index with $z\in V_m$. This index exists by exhaustion. The color rules agree: in a bisection the old hypotenuse is subdivided at its midpoint, which has color $c_{j-1}=c_{j+1}$, while each old leg becomes a hypotenuse. The new median has color $c_{j+1}$, **including** the midpoint $M$ and **excluding** the right vertex $C$ of color $c_j$. Thus all mesh points have one color only.

Here and below the path structure of a color is obtained from finite refinements, not by assuming anything about arbitrary continuous paths in a dense subset of the plane. Fix a triangle $T$ at level $j$. Its boundary of color $c_j$ consists of its two legs joined at $C$; its other color runs along $AB$. In both descriptions include the acute vertices just when of that color. Each color on the boundary is connected by its own straight segments. Inductively, at every split the new segment attaches to the older set of its color only at $M$; its other end is open and of the other color. The new open interiors at the same stage are disjoint. Thus at every finite refinement the set of each color in $T$ is a tree of segments, possibly with some open tips. Between two of its points there is a unique simple polygonal arc. Further refinement does not change it.

The same applies globally to any finite collection of points of a color: take a common sufficiently large ancestor and refine sufficiently far. A change to a larger ancestor does not change the arcs, since the smaller connected same-color set is inside the larger tree at a common refinement. Give each color its intrinsic metric using these finite arcs. This is a metric tree; finite sets and their joining arcs lie in finite trees. Euclidean projection is 1-Lipschitz. We use its metric completion, with the extended projection to the plane.

We detail the lifts. For each of the two colors $c$ the anchor $a_c(T)$ is $C$ if $c=c_j$ and $M$ otherwise. If $T'$ is a child, its anchor of a given color is either the same point, or a midpoint of a leg connected to $C$ along that leg. Thus for an ordinary point $x$ and its nested triangles $T_j(x)$ the sequence of anchors as $j\to-\infty$ is Cauchy in each colored tree. It defines a lift $x_c$ projecting to $x$, with
$$
d_c(x_c,a_c(T_j(x)))\le C_0 s_j,
\tag{1}
$$
where $C_0$ is an absolute constant from a geometric sum. These anchor walks need not be simple; it is the **tree arc** we use, after eliminating any retracing.

For clarity, the following elementary completion facts apply. Arcs between Cauchy approximants to distinct endpoints stabilize on every middle part away from the endpoints. Indeed, changing the endpoints of a finite-tree arc by distances at most $\delta$ leaves the old arc minus its two end pieces of length $\delta$ inside the new arc, by uniqueness of the finite-tree path. This holds also with old and new exchanged. Taking increasingly accurate approximants gives the arc in the completion: parametrizations at constant speed converge uniformly, since the middle overlap is traversed in the same order with arclength origins differing by at most $\delta$ and the remaining portions are within $O(\delta)$ of their endpoints. Distances along the limit equal the parameter differences in arclength. The tree identities pass to the completion, in particular the four-point inequality
$$
d(a,b)+d(c,d)\le\max\{d(a,c)+d(b,d),d(a,d)+d(b,c)\},
$$
where $d$ here denotes the tree metric. It implies uniqueness of these geodesic arcs by applying it to the two endpoints and the points at the same fraction along two proposed geodesics.

Every closed middle part of an arc between ordinary lifts is therefore part of a finite polygonal tree arc. Its projection is injective there, and neither ordinary endpoint projects onto any interior point. Hence the projected arc is simple, of finite length, and piecewise linear with possible accumulation of its pieces only at the two endpoints. It is a feasible route in the sense of Aldous §2.2. Its Euclidean arclength equals the tree distance by exhaustion by middle parts and the 1-Lipschitz projection.

## 3. Selecting the route and bounding its length

For distinct ordinary $x,y$ take their finest common triangle $T\in\mathcal T_j$. They are in opposite children, with separating median $CM$. Use the projected arc from $x_c$ to $y_c$ in color
$$
c=c_{j+1},
\tag{2}
$$
the color of that median. This is symmetric in the endpoints. Two same-color routes meeting at two points coincide between them: each interior meeting point has a unique preimage among the original tree points, and any shared ordinary endpoint uses the same lift. Apply tree uniqueness. Routes of different colors have disjoint interiors, containing no ordinary points, so they can share at most one point unless they are the same endpoint pair, when (2) fixes the same color. This proves route compatibility, including for intersections that are not sampled cities.

We verify an absolute bound $d_c(x_c,y_c)\le C|x-y|$. This matters when $T$ is very large compared with the separation $d=|x-y|$. The chord $xy$ crosses $CM$, so both points are within $d$ of it. If $s_{j-1}\le100d$ use (1) at $T$ for both. Otherwise choose $k\le j-1$ with $20d\le s_k<20\sqrt2\,d$. The level-$k$ triangle of each point touches $CM$ in its closure. To see this, $CM$ is a union of edges in that mesh. Disjoint closed triangles and edges of the mesh have separation at least $s_k/\sqrt2$: after normalization their vertices have integer coordinates and edge lines have normals among $(1,0),(0,1),(1,1),(1,-1)$ with integer offsets. A minimum positive separation is attained by a vertex against an edge or another vertex.

Each of the two triangles touches the median at a point **other than $C$**. If the triangle contains $C$, recall that each of the two children at $C$ has acute angle $\pi/4$ there. Further bisections at a triangle's right angle preserve the full acute angle in the unique subtriangle containing that acute vertex. Hence a triangle incident with $C$ on either side actually shares an interval of the median. Choose contact points $z_x,z_y\in CM\setminus\{C\}$ for the two triangles. These points have color $c$, and each is on the connected boundary part of its triangle of that color, even if it is just a vertex. The corresponding anchor can reach it along that boundary in length at most $4s_k$. By (1) each lift can thus reach its contact point at cost $O(s_k)$. The interval between the contacts belongs to the median of color $c$, and has length at most $d+2\sqrt2\,s_k$. This proves the claimed bound across arbitrarily large seams.

All rules are measurable: membership, first common level and the arcs between finite-level anchors are determined by countably many mesh and finite-tree operations; the projected routes are uniform limits of such arcs. For any prescribed finite list the construction is valid almost surely, and it is consistent upon deleting cities because (2) never uses the other cities. These rules thus specify the measurable finite-dimensional distributions required by Aldous (2.6)–(2.8) and (2.13). One may define the rule arbitrarily on the null exceptions for fixed labels. It works simultaneously on all ordinary points and hence on the countable, independent, coupled Poisson samples used in the definition. The similarity invariances follow from §1 and equivariance. The deterministic bound gives finite mean length at unit separation, and the mean strictly exceeds one: the chord direction of prescribed distinct points almost surely is not any of the countably many mesh directions, whereas a length-minimizing Euclidean route would have to be straight.

## 4. A closed-submesh bound for all truncated routes

Fix $r>0$ and choose $k$ so that
$$
r/(4\sqrt2 C_0)<s_k\le r/(4 C_0).
$$
For each color $c$ let $F_c$ be the union of the **closed** edges of the single triangular mesh $\mathcal T_{k-1}$ whose interiors and both endpoints have color $c$. These are two disjoint closed sets. Indeed the mesh is locally finite and edges meet only at shared endpoints, whose colors are single-valued.

Consider the route of any pair of ordinary cities $x,y$ of selected color $c$. In the tree it is contained in the union of the arcs
$$
x_c\longrightarrow a_c(T_k(x))
 \longrightarrow a_c(T_k(y))
 \longrightarrow y_c .
\tag{3}
$$
This follows by the finite tree identity and passage to the limit, or the tree property of the completion. End arcs in (3) have length at most $r/4$ by (1). For the middle arc the two anchors are vertices of $\mathcal T_{k-1}$, since they are either a level-$k$ right vertex or a hypotenuse midpoint. Both belong to the same-color tree in a sufficiently large ancestor refined down to level $k-1$. Its joining arc is unchanged by any subsequent refinement. All its segments lie in the edges of $\mathcal T_{k-1}$, and it can turn or change edges only at vertices of that mesh. As it is simple with endpoints at vertices, it uses **whole** mesh edges, never an open tip at a vertex of the opposite color. It is consequently contained in $F_c$. We have proved
$$
R(x,y)\setminus\big(\overline B(x,r)\cup\overline B(y,r)\big)\subset F_c .
\tag{4}
$$
Here $R(x,y)$ denotes the selected route. This is a uniform inclusion for all ordinary pairs, not just for a fixed locally finite sample.

Recall $S(\lambda)$ is the union of routes on the rate-$\lambda$ Poisson cities $\Xi(\lambda)$, coupled by increasing the arrival parameter. By (4), the set $E(\lambda,r)$ of their portions outside the two endpoint disks, and even the union $E(\infty,r)$ over all $\lambda$, lie in $F_{\rm red}\cup F_{\rm blue}$. Their length densities are at most $C/r$, by the mesh spacing and uniform shift. In particular (2.20) holds.

To check the full sampled networks, take $r=1$ in (3). Beyond the fixed mesh, only two end arcs per city need be included, one for each possible color to its level-$k$ anchor. They have length at most $1/4$ each and stay within the corresponding disk. Thus inside every bounded window the total length is bounded by the local mesh length plus half the city count in the $1/4$-enlargement of the window. This has finite expectation at every finite intensity. In particular (2.14), (2.16) and the sampled-network requirements hold; monotonicity under adding cities follows from pairwise selection, and spatial scaling changes the Poisson intensity by the inverse squared factor as required. Together with §3 this proves the full SIRSN axioms.

## 5. Infinite arms of both colors survive the truncation

Almost surely for every city $x$ of $\Xi(1)$ there are arbitrarily distant cities $y$ of $\Xi(1)$ with either prescribed route color from $x$. To see this first insert a fixed ordinary $x$, conditional on the hierarchy. For every $j$ consider the sibling of $T_{j-1}(x)$ inside $T_j(x)$. This triangle has area $s_j^2/4$, so the part outside $B(x,s_j/10)$ has area at least $(1/4-\pi/100)s_j^2$. The Poisson void probabilities are summable as $j\to+\infty$. Almost surely every sufficiently large such sibling contains a city at least $s_j/10$ away. The pair's finest common triangle is $T_j(x)$, so (2) gives the alternating colors. The simultaneous assertion for actual cities follows by the Poisson insertion formula, first in bounded windows and then on the plane.

Take one such city $x$ and one color. For $y$ of this color at distance $D>6$ from $x$, follow its route from $x$ to the first hit of the circle of radius $D/2$ about $x$. Keep the part starting at the **last** hit of radius 2 before that first hit. This arc lies entirely outside both closed unit endpoint disks, since its points are at distance at least 2 from $x$ and at least $D/2$ from $y$. It is a connected subset of $E(1,1)$, in $F_c$ by (4). The fixed radius-2 circle meets $F_c$ in only finitely many points by local finiteness of the mesh. Along a subsequence with $D\to\infty$ the initial point of these retained arcs is therefore the same. Their union is connected and unbounded.

This works for both colors. The two unbounded connected sets cannot lie in the same component even after passing to $E(\infty,1)$: the disjoint closed sets $F_{\rm red},F_{\rm blue}$ separate every subset of their union into relatively open-and-closed color parts. Indeed the two unbounded sets constructed are path-connected, and even the Euclidean closure of $E(\infty,1)$ remains in the union of the two disjoint closed submeshes. This proves the negative answer to Open Problem 7.

## 6. Exactly two singly infinite geodesics

Add the origin as a city. The same sibling argument gives arbitrarily distant destinations of both colors. For each color $c$ and each triangle $T_j(0)$ the part of its boundary of color $c$ is a connected tree arc or two joined segments, with acute endpoints included according to their colors. The route of color $c$ to any destination outside the triangle must first hit this part at an original tree point, since its interior projects entirely to the color tree. The first-hit path is the same for all such destinations: if two first hits differed, the two initial paths, after their branch, would provide a tree arc between those hits going through the interior, whereas another arc lies on the same-color boundary. This contradicts tree uniqueness. If the hits agree, uniqueness gives the same initial path.

These common initial paths are nested as the triangles increase (take a destination beyond both triangles). Their lengths tend to infinity by exhaustion of the plane. Their union is a simple ray: any finite initial portion is part of an actual route, and the ray escapes every bounded set. For the latter assertion, once a path in the tree has reached the color boundary of a triangle on its way to a point outside, it cannot return to the interior and exit again, by uniqueness of the boundary arc. Applying this to the nested paths proves escape. The ray is a singly infinite geodesic in the sense of §2.3 of Aldous. The two rays meet only at the origin.

Conversely every finite initial portion of a singly infinite geodesic is an initial subroute to some sampled city. The color cannot change, by disjointness of route interiors across colors. The witnessing destinations for arbitrarily long prefixes must be arbitrarily far away by the uniform stretch bound. Hence this geodesic has the common initial paths just constructed for that color and is their union. This also works for any fixed positive Poisson intensity, with the same rays under increasing samples. In particular the variable $G$ of Aldous, Corollary 6.5, equals two almost surely.
