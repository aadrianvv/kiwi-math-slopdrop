# Affine lattices of hives and two-sided unimodular moves

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r520.md). This is not peer review or formal verification.

*Research draft; proposed proof, pending independent review.*

Let $P$ be a nonempty ordinary triangular hive polytope with fixed boundary values, one corner normalized. Write $L=\operatorname{span}(P-P)$, $\Lambda=L\cap\mathbb Z^N$, and $d=\dim P$. We use the lattice of all hive values in the chosen normalization. A **cycle move** is the signed indicator of the primal vertices enclosed by a simple cycle of the triangle-dual graph. Its sign records orientation; the values on the boundary vanish.

**Theorem 1 (graph and intrinsic coordinates).** For arbitrary boundary data the motion space $L$, with its lattice $\Lambda$, is integrally isomorphic to the circulation space of a finite simple subcubic graph. The graph has planar blocks. In its construction the coordinates of a circulation are actual unit-edge increments of the hive motion. Its simple circuits lift to cycle moves. There is a lattice basis of cycle moves such that every rhombus slack has integral row of $\ell_1$ norm at most six and entries of absolute value at most two in this basis.

In particular for integral boundary, using an integral hive as origin, $P$ has a description in intrinsic lattice coordinates involving only $O((d+1)^6)$ distinct necessary inequalities, regardless of the number of parts. Every vertex has denominator at most $12^{d/2}$. Neither a bound on denominators by a constant independent of $d$ nor integrality of all vertices is intended.

**Theorem 2 (two-sided basis).** Suppose the integer hull $Q=\operatorname{conv}(P\cap\mathbb Z^N)$ has an integer point $h$ in its relative interior. Then $h\in\operatorname{relint}P$. There exists a basis $c_1,\ldots,c_d$ of the **whole lattice** $\Lambda$, consisting of cycle moves, with
$$
 h+c_j,\ h-c_j\in P\qquad(1\le j\le d).
$$
Thus the integer hull contains a lattice copy of the standard cross-polytope centered at $h$; in particular $\operatorname{aff}Q=\operatorname{aff}P$ and $|P\cap\mathbb Z^N|\ge 2d+1$. Every chordless circuit in the graph of Theorem 1 works in both signs, and a basis consisting of such circuits can be chosen. No assertion is made that the six-bound basis of Theorem 1 has the two-sided property: the choice of basis in Theorem 2 may differ.

The results concern the structure of individual affine lattices and simultaneous moves at a center, not novelty for numerical classifications of stretched Littlewood–Richardson coefficients. In particular the [13 December 2026 preprint *On stretched Littlewood-Richardson polynomials*](https://hexagonmath.org/2612.01809), [indexed here](https://aixiv.online/abs/2612.04516), announces the multiplicity-three and fixed-multiplicity finiteness statements by a different method. Neither statement is claimed as a new result here.

**Inputs and comparisons.** We use the hive model and the integrality of some hive at feasible integral boundary from [Knutson–Tao](https://arxiv.org/abs/math/9807160), the latter only for the intrinsic-coordinate application. Our starting points for the proof are the flatspace routing and shortening arguments of [Bürgisser–Ikenmeyer (BI)](https://arxiv.org/abs/1204.2484). In particular BI §6.1, Lemma 6.3 and Theorem 6.6 supply the canonical turns and the side totals; their Figures 6.1–6.6 include the local parallelogram and rhombus paths. BI Theorems 3.11–3.12 concern detection of legal moves and connectivity. The graph below instead represents **all affine motions at once**, with exact edge increments, not the rerouted side totals of a given flow. It is obtained by a rigidity argument at a relative-interior hive. The two-sided chord test is a further step at integral centers. Crossings and component decompositions of honeycombs are classical: compare [Knutson–Tao–Woodward, Lemma 4 and Theorem 3](https://arxiv.org/abs/math/0107011) on clockwise overlays and facets. Here no genericity, simple-degeneracy or regular-boundary restriction is imposed. In the completely nonflat case the ordinary dual circulation model already gives the graph in Theorem 1.

**Further priority credit.** [Buch, §§2–3](https://arxiv.org/pdf/math/9810180v1#page=5) already uses the graph with side-increment labels and independently crossed opposite sides of a rhombus in the case of flatspaces consisting only of unit triangles and unit rhombi; its graph agrees with the one below in that restricted regime after suppressing subdivisions. [BI, §8](https://arxiv.org/pdf/1204.2484v2#page=34) also contains the hexagonal contour mechanism, and Claims 8.4 and 8.6 imply nonflat sign-support existence for preserving cycles. We use those prior mechanisms to model the entire affine lattice for arbitrary flatspaces, to prove the planar-block restriction, and to upgrade the legal moves to a two-sided whole-lattice basis at the stated centers.

## 1. Turns and a support lemma

For an internal unit edge $e=xy$ denote by $a,b$ the opposite vertices of its two incident triangles. The inequalities are
$$
 s_e(u)=u(x)+u(y)-u(a)-u(b)\ge0.
$$
Fix a hive $f$. The edges with $s_e(f)=0$ are flat. Write
$$
 T_f=\{u:u|_{\partial}=0,\ s_e(u)\ge0\text{ on all flats}\},
 \qquad L_f=T_f\cap(-T_f).
$$
These are the tangent cone and its lineality. The cone is the positive hull of $P-f$. At a relative-interior hive, $T_f=L_f=L$.

The maximal flatspaces of $f$ are the convex polygonal domains of affinity of its piecewise linear interpolation. Indeed the rhombus inequalities express concavity across the edges of the triangulation, and equality joins adjacent triangles in the same supporting plane. Their full sides match. If $p,x,q$ are consecutive collinear vertices on a side with $x$ internal to it and $p,u,v,q$ are consecutive neighbors of $x$ on the other half-fan, then
$$
 s_{xu}(f)+s_{xv}(f)=2f(x)-f(p)-f(q)=0.
$$
Thus on that half-fan all three triangles are joined, precluding any extra subdivision. The increments along nonflat internal unit edges separate $L_f$: a vector in $L_f$ is affine on each flatspace, and zero increments would make it zero on the connected polygonal skeleton including the external boundary, hence everywhere.

Draw the dual graph with triangles as vertices. Orient dual crossings with the higher primal value on the left. A simple directed cycle defines the potential 1 on its left and 0 on its right, normalized by subtracting the constant boundary value; this is its cycle move. A cycle is **preserving** if its move belongs to $T_f$. For a simple cycle this is equivalent to the following two local rules:
1. a left turn omits a nonflat side of its triangle (the external boundary counts as nonflat);
2. consecutive right turns never cross a flat edge between them.

Indeed negative slack of a binary indicator at a flat edge requires either two low endpoints and at least one high opposite vertex, or one high endpoint and both opposite vertices high, exactly the two forbidden configurations.

**Support lemma.** If $u\in T_f$ has a nonzero increment on some nonflat internal edge, there is a preserving simple cycle whose crossings of nonflat edges all have the prescribed nonzero signs of $u$. At a relative-interior $f$ this cycle necessarily crosses at least one nonflat edge.

For the proof take $u$ rational with the same nonflat signs and zeros, then integral after scaling: all defining conditions are rational, even for real $f$, since only its flat set matters. On each flatspace $u$ is a hive. Apply [BI §6.1](https://arxiv.org/pdf/1204.2484#page=21) to its integral flow. In clockwise order along a side the successive primal increments are the inward fluxes and are weakly decreasing. The canonical paths realize the total positive entries and negative exits in absolute value, entering at the first and exiting at the last unit. Thus every used unit of a side has the required sign. Joining paths across matching sides gives a nonempty system of closed walks satisfying the two rules, without immediate reversals. No external edge is used. Only these two rules and the sign condition on nonflat crossings will be needed from now on.

Take a shortest nonempty such walk. If it repeats a directed edge, exchange the continuations at two passages. This splits it, and at least one new pairing is valid: two forbidden right-right pairings would have made the original pairings forbidden as well. If an edge is traversed in opposite directions, it must be flat by the sign condition. Extend the opposing passages to a maximal reverse arc; they must diverge at its ends, since complete reversal agreement would entail an immediate backtrack or an edge equal to its reverse. At a divergence the two turns use distinct other edges and have equal hand. For two left turns replace them, on the returning portion of the walk, by the single right turn joining the other two edges. This is valid since both those edges are nonflat by the omitted-side rule. For two right turns, at the other end of this flat edge both turns must be left, with different other edges since a reversal changes hand. Apply the preceding shortcut there. Each valid shortcut gives a nonempty shorter walk using only retained crossings, impossible. Repetition of a triangle would repeat some undirected edge by trivalence, so the walk is simple. This proves preservation. At a relative-interior hive its nonzero move belongs to $L_f$, so the separating property gives the last assertion.

## 2. The graph

Take $f\in\operatorname{relint}P$. For every nonzero $u\in L$, the support lemma provides a nonzero binary cycle in $L$ sign-compatible on all nonflat edges. Subtract the largest positive multiple preserving those signs weakly; this kills at least one nonzero nonflat increment and creates none. Repeating gives a decomposition of $u$ into such cycles with nonnegative real coefficients. For integral $u$ the coefficients are integral, since every nonzero increment of a binary cycle is a unit.

A binary cycle in $L$ is affine on each flatspace. If it varies on a flatspace, at a nonconstant unit triangle its two equal values give the direction of its level lines. The whole polygon must lie between **two consecutive grid lines** of that direction. In particular all variation on a given flatspace is spanned by such width-one directions. There are the following possibilities.

* On a single unit triangle the affine increments are arbitrary with sum zero around its sides.
* On a unit rhombus the two slopes are arbitrary: opposite sides have the same increments when oriented in parallel. There are two channels connecting opposite sides, viewed as crossing **without** joining.
* If there is just one width-one direction, the polygon is a strip between two rows. Its parallel boundary sides have zero increments, and its two transverse unit sides are paired in a single channel. Indeed the polygon is the hull of its two row intervals, and either transverse side joins consecutive rows. All slopes are multiples of the row increment.
* With no width-one direction all increments vanish.

These alternatives exhaust the possibilities: two distinct width-one directions put the polygon in a unit rhombus, whose full-dimensional grid subpolygons are the whole rhombus and its two unit triangles. We have listed the allowed local patterns prior to enforcing edge matching, not asserted that all such slopes occur independently in the global hive.

Form a graph $\Gamma$. A singleton triangle is a vertex with three ports. A channel is a vertex with two ports, with two separate vertices for the crossing channels of a rhombus. The ports correspond to the listed unit sides. Connect matching ports across nonflat edges. A port at the outer boundary, or opposite a side where the increments must vanish, has no edge and carries zero. The graph is simple: distinct convex flatspaces intersect along at most one straight segment, and their port sides are entire unit sides. The maximum degree is three.

The map from $L$ to edge coordinates records the signed increments at these matched ports, with arbitrary consistent dual orientations. At every vertex the signed flows sum to zero by the local description. Conversely, a circulation specifies a unique system of increments in each flatspace by those local affine rules, setting absent-port and forced-zero increments to zero. The assignments match across all sides, and sum to zero around every unit triangle. Hence they integrate to a single boundary-normalized function on the simply connected triangular grid. This function vanishes on the outer boundary and has zero slack on all flats, so belongs to $L$. Integral data are carried to integral data in both directions: the row rule and opposite-side rule have integral coefficients in the lattice coordinates of a unit triangle. This proves the isomorphism of lattices, including $\dim P=|E(\Gamma)|-|V(\Gamma)|+\#\mathrm{components}(\Gamma)$.

**Planarity of the blocks.** Give a simple circuit of $\Gamma$ unit flow. The support lemma applied to its lift yields a preserving simple dual cycle supported on a nonempty subset of the circuit in graph coordinates. Conservation forces this to be the whole unit circuit. In particular its lift is binary. It cannot traverse both channels of a single rhombus: an affine function with both successive slopes nonzero there has range at least two if integral. Since every two vertices of a 2-connected block lie on a common simple circuit, the two channels cannot belong to the same such block. Drawing the graph in its polygons with crossings only between those channels therefore embeds each block in the plane.

## 3. Sparse coordinates

In each cyclic block choose the oriented bounded facial circuits of its planar drawing. These are simple and form an integral basis of its circulation lattice: with the unbounded face labelled zero, successive differences across edges integrate to integral face labels by conservation around vertices. Equivalently these labels are the circuit coefficients. Bridges carry zero and all these bases together form an integral basis of the full lattice. Every graph edge is in at most two selected circuits. Its coordinate row has $\ell_1$ norm at most two.

For a nonflat $xy$, in the triangle $xya$ we may express the value at $a$ as the value at $x$ or $y$ plus a single signed graph-edge increment or zero. Indeed in a singleton triangle use an incident edge. In a rhombus at least one of $xa,ya$ is a boundary side. In a strip every unit increment is zero or the signed transverse increment. The analogous statement holds for $b$. Consequently $s_{xy}$ on motions is a sum of at most three signed graph-edge coordinates: the two used for $a,b$, and possibly the increment on $xy$ itself. Flat rows are zero. This gives the norm-six bound. The entrywise bound of two follows from binarity of every chosen circuit lift.

For integral boundary choose an integral base hive, translate, and use these coordinates. Right sides are integral. The possible integral rows have support size at most six and bounded entries, so retaining the tightest bound for each row gives the stated inequality count. Their Euclidean norms are at most $\sqrt{2\cdot6}$. Cramer's rule on $d$ independent tight rows and Hadamard's inequality give the denominator bound, using the integral lattice isomorphism. This proves Theorem 1.

## 4. Why an integer center of the integer hull is an actual interior point

Now let $f$ be any integral hive, not yet assumed interior. We first prove: for every linear subspace $S\subseteq L_f$, if $T_f\not\subseteq S$ there is a preserving simple cycle outside $S$.

Choose $\dim S$ nonflat increments giving independent coordinates on $S$. Subtract from some vector of $T_f\setminus S$ the unique vector of $S$ canceling these increments. The result $u$ remains in $T_f\setminus S$ because $S$ is in its lineality space. If there is a nonzero nonflat increment, the support lemma gives the desired cycle, since its move is nonzero but avoids all the chosen coordinates.

Otherwise $u$ vanishes on the flatspace skeleton but is nonconstant on some flatspace. There it is concave, zero on the boundary, and nonnegative. A $60^\circ$ corner would have a unit triangle with three zero vertices giving a zero upper supporting plane. Hence the polygon is hexagonal with all angles $120^\circ$. The indicator of the interior vertices, zero elsewhere, is tangent at $f$. On a flat edge inside the polygon with one endpoint on the boundary, one acute is on the boundary, using the supporting ray adjacent to the inward unit edge. If both endpoints are on the boundary and an acute were interior, the other acute would lie on supporting sides from both endpoints, forcing a $60^\circ$ corner. This proves the flat inequalities; other flatspaces are untouched. The nonzero indicator decomposes into vertex-disjoint simple dual contours, since each triangle has zero or two crossings. Each is preserving by the binary local rules and avoids all nonflat edges, as required.

We record the shortening detail used here and again below. In an integral hive $f$, a preserving simple cycle $J$ can fail legality only at a **bad chord**: an unused dual edge across $xy$ with $s_{xy}(f)=1$, both $x,y$ low, both $a,b$ high in the unnormalized left indicator $\xi$ of $J$. The bad primal edges form a forest. Otherwise a primal circuit separates the plane, yet $J$ crosses none of it and visits both incident triangles of each of its edges.

At a leaf $x$ of this forest, split $J$ at the dual chord across $xy$ into shorter cycles using that chord in opposite directions. Their moves sum to the old one. The piece retaining $xa,xb$ around $x$ is preserving. To check it, list neighbors $y,a,u,w,v,b$ cyclically around $x$, which is interior by the three internal edges $xy,xa,xb$. The two new turns are right and the chord nonflat. A new violation would have to be a pair of consecutive right turns across a flat $xa$ or $xb$, say $xa$. Then $\xi(u)=1$ since the retained adjacent turn there is right. The hexagon identity gives
$$
 s_{xw}(f)+s_{xv}(f)=s_{xy}(f)+s_{xa}(f)=1.
$$
If $xw$ is flat, preservation forces $\xi(w)=1,\xi(v)=0$ from $\xi(u)=1$, making $xv$ bad since $\xi(b)=1$. If $xv$ is flat, the same reasoning uses $\xi(b)=1$ to make $xw$ bad. Either contradicts the leaf condition.

A shortest preserving simple cycle outside $S$ must now be legal. Otherwise its preserving leaf split lies in $S$ by minimality, and subtraction leaves the other piece preserving and outside $S$, again impossible. At $f=h\in\operatorname{relint}Q$ integral, take $S=\operatorname{span}(Q-h)$. Each inequality tight at $h$ is tight on all of $Q$, so $S\subseteq L_h$. The result just proved forces $T_h=S=L_h$, since every legal move lies in $S$. Thus $h$ belongs to $\operatorname{relint}P$.

## 5. Chordless circuits work in both signs

Construct $\Gamma$ at this $h$. Let $c$ lift a chordless simple circuit. It is a binary cycle by Theorem 1. Both $c$ and $-c$ are preserving since $T_h=L$. If either sign is illegal, use that sign and split at a bad leaf as in §4. One piece is preserving. The other is also preserving by subtraction because this tangent cone is linear. Hence **both** split moves are in $L$, and are affine on every flatspace.

At a triangle $xya$ incident to that chord, the old binary labels on $x,y,a$ are $0,0,1$. The two split labels there are $0,1,1$ and $1,0,1$ (boundary normalization does not affect this test). This triangle is a singleton flatspace: $xy$ is nonflat already, and if $xa$ were flat the second split would give the other opposite vertex value $1+1-0=2$ by affinity. Similarly $ya$ cannot be flat by the first split. The opposite triangle $xyb$ is a singleton by the same argument. The bad chord therefore gives a graph edge directly joining two vertices of the original graph circuit, not traversed by that circuit. It is an actual chord, contradicting chordlessness. This proves the two-sided claim separately from the circulation description.

Finally every 2-connected planar block has an integral cycle basis of chordless circuits. If no face has a chord use the bounded faces. Otherwise a chord $vw$ of a face separates the two open boundary arcs between $v,w$: in the closed disk on the nonface side the chord cuts that disk in two, with no other graph edge crossing it. Split the graph along $vw$ into smaller subgraphs sharing only $v,w$ and that edge. Their integral circulation lattices sum directly to the old one: on each side keep the nonshared edges and use the unique integer on $vw$ restoring conservation. These two integers add to the original one. Each side is induced on its vertices, so chordless circuits remain chordless in the full graph. Recurse, taking blocks again as needed; a chord of a circuit would be in its own block. This gives the required lattice basis and proves Theorem 2.

## 6. Two elementary checks

* A side-three grid with every slack one has one free internal vertex and the two opposite unit changes there. One realization in coordinates with unit directions $(1,0),(0,1),(1,1)$ is $h(i,j)=-(i^2-ij+j^2)$, restricted to $0\le i\le j\le3$; affine functions may be added without changing slacks.
* Restrict the same quadratic to side four. The dual cycle around two adjacent interior vertices still belongs to the circulation lattice. Decreasing both values by one makes the slack of their joining edge $1-2=-1$. That dual edge is a chord of the cycle. Thus a general simple circuit need not work in both signs; the chordless qualification in §5 matters.
