# The mean spectral size for arbitrary quads

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r465.md). This is not peer review or formal verification.

We answer [Garban–Pete–Schramm (GPS), *The Fourier spectrum of critical percolation*, §11 Question 6](https://arxiv.org/pdf/0803.3750#page=91). The point is a uniform first-moment bound, not just tightness in probability. We use no boundary regularity beyond the quad assumption.

## 1. Result

Use critical site percolation on the triangular lattice or critical bond percolation on the square lattice. For a fixed quad $Q$ in the sense of [GPS §2.1](https://arxiv.org/pdf/0803.3750#page=17), let $f_{RQ}$ be the crossing sign on its dilate, $P$ the pivotal bits and $S$ the spectral sample. Write $a(r)=\alpha_4(r)$ for the full-plane alternating four-arm probability to radius $r$ from a fixed admissible microscopic scale, and $m(r)=r^2 a(r)$, with bounded-radius conventions.

**Theorem.** As $R\to\infty$,
$$
                      \mathbb E|S|=\mathbb E|P|\asymp_Q m(R).
$$
In fact for some absolute $\xi>0$, the contribution from bits within distance $\delta R$ of the boundary is $O_Q(\delta^\xi m(R))$ for $1/R\le\delta\le1$.

The equality holds bit by bit by Parseval, and the lower bound already follows from the bulk estimate [GPS Lemma 3.1](https://arxiv.org/pdf/0803.3750#page=25). GPS Theorem 7.4 proves a tightness result for general quads, not this mean upper bound. The argument below is about Question 6, not the sharp lower-tail question immediately following it.

We use RSW, Harris association, BK for increasing events (in either color), and these standard consequences of arm estimates and quasi-multiplicativity: for $1\le b\le r$,
$$
      m(b)/m(r)\le C(b/r)^\kappa,\qquad
      \alpha_6(b,r)\le C(b/r)^{2+\kappa}                         \tag{1}
$$
for some $\kappa>0$. Here $\alpha_6$ is alternating in the full plane. See [GPS §§2–3 and Remark 4.6](https://arxiv.org/pdf/0803.3750#page=39), [Schramm–Steif, Appendix A, Corollary A.8](https://arxiv.org/pdf/math/0504586#page=59), and [CAPACITY, §1](../r414-percolation-polar-sets/CAPACITY.md). Fixed-factor changes of the radii and bounded changes of lattice drawing are immaterial to these inequalities. We take balls in the maximum norm. All constants below are independent of the fine structure of the boundary.

**Idea.** In a region where only the west side of the quad is accessible, turn a potential pivotal near that side into a compulsory patch with a local west start. If two patches are compulsory for reaching the same terminal, a path with the fewest visits forces **three different full-plane open crossing components** in an annulus about one patch. This is a six-arm cost, not merely a cost for three open paths. Separate the terminal choices using BK. Regions where a second side becomes accessible are handled by ordered crosscuts and an exponentially decaying gate estimate.

## 2. Conventions for the boundary

We first prove the upper bound for simple polygonal disks $D$ contained in a ball of radius $C_0 R$, with opposite marked arcs at distance at least $c_0 R$ from each other, where $c_0>0$ and $C_0<\infty$ are fixed. Work in general position: the boundary avoids tiling vertices, is transverse to tile edges when it meets them, and its marked points are in tile interiors. We may take small generic perturbations also with respect to the finitely many auxiliary boxes we use. The extension to the exact GPS convention for any Jordan quad is in §7.

Use the GPS color sets, white for open. For the square lattice these are the half-unit squares centered at primal vertices (always white), dual vertices (always black), and edge midpoints (the random bits). Use paths in the **plane interiors** of the respective color sets, allowed to touch the boundary of the polygonal disk. This convention suffices for crossings in general position: a path in the closed white set can be moved to its interior, with endpoints on the marked arcs and otherwise inside the disk. Indeed the white interior near a point of its closure is locally connected through that point's neighborhood: around each tiling vertex the incident white sectors are consecutive, or all sectors are white. In the square tiling two diagonally opposite white random cells always have the intervening white vertex cell. On the polygon boundary the local picture is a sector in a tile, or a transverse cut across a tile edge. Thus one can cover the path by finitely many such neighborhoods and join successive nearby interior points in them; endpoints can also be put in the relative interiors of the desired arcs. Likewise for black. The two crossing alternatives, white between its two target arcs or black between the other two, are exclusive and exhaustive by planar duality (equivalently by the disk crossing alternative of §7).

For a pivotal bit, draw a simple white crossing in its white state and a simple black crossing in its black state. These can be polygonal crosscuts in general position, meeting transversely at finitely many points, all in the bit tile. Their total number of intersections is odd. Their portions outside that tile have the same colors in either state. When working from one of the four sides we call it $W$, the opposite $E$, and label the other two $N,S$. Its crossing color will be called open, with the order of the bits and of the crossings interchanged if necessary. In particular the local argument will apply equally to a black start.

## 3. A six-arm counting estimate

Use centers on a grid of spacing $s/128$, $s\ge 2^9$. For $s\le r$ call a center tall to $r$ if there are full-plane alternating six arms from radius $100s$ to radius $r$. Treat this as automatic when $r$ is less than a fixed large multiple of $s$; bounded lattice-radius adjustments are allowed. For any fixed $C_1$ and positive integer $k$, the number $N$ of such centers in a deterministic ball of radius $C_1 r$ satisfies
$$
                            \mathbb E N^k\le C(k,C_1).              \tag{2}
$$
Here and below an annulus test uses only bits at bounded distance from the annulus.

Here is a proof. Put $\beta=2+\kappa$ from (1). For $j\le k$ distinct centers the joint probability is at most
$$
         C(j,C_1)(s/r)^\beta\prod_{e\in T}(s/\ell_e)^\beta,          \tag{3}
$$
where $T$ is a minimum spanning tree of the centers with edge lengths $\ell_e$. Induct on $j$, the one-point assertion being (1). Delete a longest edge of length $L$; the two resulting groups are at distance at least $L$ from each other, each remaining tree is minimal in its group and the total diameter is at most $(j-1)L$. Use the induction bound separately to scale $r'=\min(r,L)/10$; the group diameters are at most a constant times $r'$ depending only on $j,C_1$. If $r'$ is only a bounded multiple of $s$ or smaller, the group bounds are trivial with adjusted constants. Otherwise their tests use disjoint bits. When $r>4jL$ use also the independent exterior annulus from $2jL$ to $r$ about one point, costing at most $C(2jL/r)^\beta$ (enlarge its inner radius by a fixed multiple of $s$ if needed). The two root factors and this exterior cost give at most $C(j,C_1)(s/r)^\beta(s/L)^\beta$, as also when $r\le4jL$, since $L\le 2C_1r$. This proves (3). Sum over labeled trees, rooting one vertex with $O((r/s)^2)$ choices and noting that from any parent the sum of $(s/\ell)^\beta$ over distinct child locations is bounded. This bounds factorial and hence ordinary moments.

## 4. Local patch estimate

Fix scales $t\ge A s$, with $A=2^{20}$, and a coarse center $p$. Consider components $K$ of $D\cap B_{t/2}(p)$ that meet the inner ball $B_{t/32}(p)$ and whose true disk boundary in $B_{t/2}(p)$ is on $W$ only. The latter means $K\cap\partial D\subset W$. All the sets here can be taken closed except for the open color tests. Let a **terminal** $F$ be a path component of the open part of
$$
                  K\cap\{t/8\le |u-p|_\infty\le t/2\}
$$
joining the two rims. Work with the pair $(K,F)$. For $q$ on the $s/128$ grid in $B_{t/32}(p)$ write $B_q=B_{16s}(q)$. Call $q$ active for $(K,F)$ if

1. there is an open path in $K$ starting in $W\cap B_q$ and ending in $F$;
2. every open path in $K$ from $W$ to $F$ meets $B_q$.

Let $H_q$ be the event of activity for at least one such pair. For every $\epsilon>0$,
$$
                    \sum_q\mathbb P(H_q)\le C_\epsilon(t/s)^\epsilon.          \tag{4}
$$

**Number of terminals.** Terminals supporting activity cannot meet $W$, by the second condition. They have witnesses of disjoint occurrence of full-plane open traversals of a fixed middle subannulus, say between $t/5$ and $t/3$. To see the disjointness, take one terminal path for each pair. In this middle subannulus, including a bounded lattice margin, paths in different pairs cannot use the same open tile. A connection through that tile either joins the paths in the outer band, putting them in the same $K$ and $F$, or first leaves $D$, reaching $W$ in their component. Both are impossible. More explicitly, the paths may be taken through open tile interiors and the interiors of shared edges, by the local drawing in §2, and one can restrict to the middle portion before reading off the tile walks. A full-plane joining path across one open tile works in the open color, and up to first reaching $\partial D$ stays in the same component. This argument does not assume $D$ meets each tile in a connected set. By BK and a fixed RSW blocking circuit the number $J$ of pairs supporting activity has $\mathbb P(J\ge j)\le (1-c)^j$ with $c>0$.

**Two compulsory patches.** Fix $(K,F)$ and two of its active centers $q,q'$ at distance $d$ larger than a sufficiently large constant times $s$. Choose a polygonal open path from $W$ to $F$ in $K$ minimizing the number of visits to the two closed patches. Count a visit on each connected time interval of contact, including singletons. Paths witnessing the conditions can be taken polygonal, since the sets are polygonal with relatively open color tests. Choose the names so that the last visit is to $B_q$ and follows the last visit to $B_{q'}$.

There are three open traversals near $q$:
* the arrival between that last $B_{q'}$ and the **first** $B_q$ thereafter;
* the departure from the **last** $B_q$ to $F$;
* the beginning of a witness in condition 1 for $q$, up to reaching distance $d/4$ from $q$.

Take their crossing portions in the annulus with radii $32s,d/8$ around $q$. The first two cannot be joined locally to $W$ inside $B_{d/4}(q)$ in $K$, since continuing from the join on the chosen path would avoid $B_{q'}$. Neither can be joined there to the third traversal, for the same reason using its local start. Nor can the first two be joined in $K$ in the enlarged annulus with radii $24s,d/4$: this would eliminate at least one visit, by following the original path to the arrival, splicing, and continuing on the departure. These statements hold also with the small extra margins needed for whole-cell walks. Formally one may take the crossing portions from $30s$ to $d/7$, and test their connections from $24s$ to $d/4$.

Crucially, the three traversals are in **different full-plane open components** of the test annulus. Indeed any attempted connection from the arrival or departure that leaves $K$ must first touch $W$, which was just excluded; the whole enlarged annulus is strictly inside $B_{t/2}(p)$. Thus we obtain six alternating arms in the full plane from $100s$ to $d/32$ when the scale ratio is sufficiently large. For clarity, in a slightly trimmed annulus of whole tiles take the three separate open crossings in cyclic order. Each intervening sector has a transverse-to-the-rims opposite-color crossing, since otherwise the two open crossings on its sides connect by planar duality. This is the ordinary alternating-arm criterion. One can round the two annulus rims to tile boundaries and use the trivalent interior drawing of [CAPACITY §2](../r414-percolation-polar-sets/CAPACITY.md): the change at square vertices preserves both color connections up to bounded shifts, handled by the margins. The argument does not require three independent starts at a common point, or any color-switching theorem.

**Counting.** Put $T_q$ equal to the largest dyadic multiple of $s$ up to $t$ to which $q$ is tall, including $s$ automatically. The preceding implication gives
$$
                      |q-q'|_\infty\le C\max(T_q,T_{q'})
$$
for active centers of the same terminal. Thus centers of that terminal with $T_q=r$ lie in a single ball of radius $Cr$, not fixed in advance. Cover the coarse window by $O((t/r)^2)$ deterministic balls of radius $(C+2)r$ so every such cluster is in one. Let $M_r$ be the largest tall count to $r$ in this cover. By (2), $\|M_r\|_k\le C_k(t/r)^{2/k}$. The total active count is bounded by $J\sum_r M_r$. Cauchy–Schwarz, the tail of $J$ and then $k>2/\epsilon$ give (4). No independence of the selected center, terminal and six-arm events was used.

## 5. From a pivotal to activity

Write $B_r(x)$ for a closed ball, with $B_q$ in §4 denoting the separately specified patch at center $q$. Use $s_0=2^9$, and group bit centers $x$ by dyadic $s\ge s_0$:
$$
            s\le \max(s_0,\operatorname{dist}_\infty(x,\partial D))<2s.
$$
We only need cells meeting $D$. Let $T$ be a dyadic scale comparable to $R$, small enough that balls of radius $10T$ cannot meet opposite sides. For $s>T/A$ the contribution is $O_{c_0,C_0}(m(R))$ by the ordinary interior four-arm bound: the bit tile has to be in the disk and is a fixed positive fraction of $R$ away from its boundary, for large $R$. Constants in the choice of $T$ can depend on $c_0,C_0$. Suppose now $As\le T$.

For a pivotal bit use the transverse crossing paths from §2. In $D\cap B_T(x)$ pick a component containing an odd number of intersections. Continue downwards through the dyadic radii to $As$ picking a nested such component at each stage. This is possible since all intersections are in the bit tile. Each selected component meets the disk boundary: from any intersection the nearest boundary is at distance at most $3s$, accessible along a segment. Stop at the largest radius $t$ for which the selected component meets only one side, called $W$. If none, use $t=As$ and call this the two-side case. For a one-side choice with $t<T$, its parent meets two adjacent sides; similarly the selected component itself does so in the two-side case. Existence of intersections, and all choices here, can be taken in the interiors of the relevant boxes. No assumption about a unique piece of $D$ in a bit tile is needed.

Assign $x$ to nearest grid centers $p$ of spacing $t/128$ and $q$ of spacing $s/128$, breaking ties deterministically. In the one-side case the selected component contains a component $K$ of $D\cap B_{t/2}(p)$ having an odd number of intersections, by the same partition argument. This $K$ qualifies for §4. Some passage of the open crossing in $K$ intersects the full opposite-color crosscut an odd number of times. Here a passage is a maximal connected time interval in $K$; one may take paths transverse to auxiliary box boundaries. One endpoint of that passage is therefore on the side of the opposite-color crosscut **not containing $W$**, and must lie on the artificial rim $|u-p|_\infty=t/2$. Indeed the only possible true endpoint in $K$ would be on $W$. Call the artificial endpoint $v$. Any path in $K$ from $W$ to $v$ must meet the opposite-color crosscut, a consequence of Jordan separation. The same reasoning applies when the chosen open color is black; we need not select a globally last intersection in both orientations.

Put $B=B_q$. Keep all bits fixed except those with whole closed tiles inside the interior of $B$. In this exterior information the terminal $F$ containing $v$ exists, by the final traversal of the outer band by the passage from an intersection to $v$. Moreover no open path in $K$ to $F$ from $W$ can avoid $B$: otherwise concatenate inside $F$ to $v$, avoiding the entire opposite-color crosscut because it has its opposite color outside $B$. These terminal and exclusion conditions hold for **every** filling of the free bits. One may choose the paths in the strict color interiors as in §2, so there is no simultaneous use of opposite colors on a tile boundary.

We detail the probabilistic comparison, since existence of an exterior exclusion alone would not give a bound on the number of opportunities. With $p,t,W,q$ fixed, consider the exterior-measurable collection of **all** eligible $(K,F)$ as in §4 with no open path from $W$ to $F$ avoiding $B$. Let $G$ say that for some pair in this collection there is an open path in $K$ to $F$ starting in $B_{4s}(q)$, avoiding $B_{s/4}(q)$, with the starting point connected **geometrically** in $K\cap B_{4s}(q)$ to $W$. The last condition has no color requirement. The pivotal witness gives $G$ independently of the bit's state: on the passage from a chosen intersection to $v$ start at its last exit from $B_{s/2}(q)$. From any point in $D\cap B_{s/2}(q)$ the closest boundary is at most $2s+s/2+s/128$ away, and the segment to it stays in $D\cap B_{4s}(q)$. Starting from a point of $K$ this segment stays in $K$, so its endpoint is on $W$. This direct segment suffices in all cases.

For $s>s_0$ the pivotal bit also requires four alternating arms to radius $s/10$ about $x$, by the interior bit test. This uses bits disjoint from $G$, which only tests colors outside $B_{s/4}(q)$ up to a bounded tile error. For $s=s_0$ use the trivial cost $1\le C a(s_0)$. Conditional on the exterior, $G$ is increasing in the free bits in the chosen color order. By Harris and RSW it occurs together with an open circuit around $B_{5s}(q)$ in the annulus of radii $5s,10s$ with probability at least $c$ times its conditional probability. Such a circuit meets the open path to $F$. Follow the circuit from the meeting inside $K$: it must meet $W$, since it surrounds a point of $W$ and cannot lie wholly in the interior of the Jordan disk. Its first boundary contact is necessarily on $W$. The circuit thus supplies the local start in condition 1, while condition 2 was retained. Consequently
$$
 \mathbb P(x\text{ has this one-side pivotal witness})
                      \le C a(s)\mathbb P(H_q).                       \tag{5}
$$
The events used on the right-hand side of the comparison, and $G$ and the small interior arm test, use only bits within $B_t(p)$. Thus the same proof with an additional required event on bits outside $B_t(p)$ multiplies the bound by that event's probability. In the two-side case we use only $C a(s)$, again local.

## 6. Ordered corner gates and summation

At scale $t<T$, a one-side witness at $p$ supplies a crosscut joining $W$ to one adjacent side, say $N$, inside $B_{3t}(p)$, accessible there from the intersection in question. This follows from the selected parent component at scale $2t$. The two-side case has the same property, labeling either of the two sides $W$ and the other $N$. Here accessibility means connection in $D\cap B_{3t}(p)$ with no color requirement. To see it, join the two boundary contacts inside the connected polygonal piece through the intersection region. Paths can be pushed slightly into the interior except at their ends and loops erased, using the spare radius and general position. At a true corner one may move the endpoints a little along the required sides. This gives a simple crosscut, with the connection to it retained. No comparison of Euclidean and boundary arclength is involved.

Fix the ordered side pair and split the coarse grid into a bounded number of classes so that centers in each class are separated by at least $40t$. Keep centers admitting such a crosscut in $B_{3t}(p)$. Order them by the **supremum** of possible $W$ endpoint parameters of these crosscuts, measured along $W$ away from the common corner. The suprema are distinct, because the closed balls are disjoint and the side parametrization is continuous. For a center $p$ with $k$ later centers, in each later ball choose a deterministic crosscut whose $W$ endpoint is beyond this supremum. It cuts off the whole actual crosscut at $p$ from $E$: the two crosscuts are disjoint, with the first one's $W$ endpoint on the corner side of the second. The intersection used at $p$ is on that same side by its local accessibility. This argument works even if different pieces of a ball admit widely separated crosscuts in boundary order.

The open crossing through the intersection must therefore visit every one of the $k$ later balls on the way to $E$. Its continuation to $E$ gives an open arm through the annulus of radii $4t,8t$ about each later center. These events are independent, have probabilities at most $1-c$ by RSW, and are independent of the local events used in (5) or its two-side substitute. They use the same bits in either pivotal state. Summed over the ordered grid class the extra factors are bounded by $\sum_{k\ge0}(1-c)^k$. At $t=T$ the number of coarse centers is itself bounded in terms of $c_0,C_0$. This is the only macroscopic-start cost.

For a given $p$, there are $O(s^2)$ bit centers per fine center $q$. Combining (4), (5) and the gate factors, the total expectation at fixed $s,t$ is at most $C_\epsilon m(s)(t/s)^\epsilon$, with constants also depending on the fixed disk bounds. In the two-side case this holds directly since $t/s=A$ is fixed. The finitely many side choices do not matter. Take $0<\epsilon<\kappa$; summation over the dyadic $t$ and then over $s$ gives
$$
 C\sum_{s\le T/A} m(s)(R/s)^\epsilon
      \le C' m(R)\sum_{s\le T/A}(s/R)^{\kappa-\epsilon}
      \le C''m(R).
$$
Restricting the sum to $s\le\max(s_0,\delta R)$ gives the stated boundary estimate with $\xi=\kappa-\epsilon$ (adjust the constant if $\delta$ is bounded below). This proves the upper bound for polygonal disks.

## 7. Exact reduction for arbitrary quads

Here are details ensuring that the general-position step does not use stability in probability to infer a mean estimate. Work at **fixed** $R$. The GPS white set $U$ is a locally finite union of closed polygons. A continuous white crossing of a Jordan disk exists if and only if there is a compact connected subset of $D\cap U$ joining its target sides.

For the nontrivial direction, components of $D\cap V$ are locally connected for any finite union $V$ of compact polygons. In fact only finitely many components have diameter at least a given $\eta>0$. Otherwise a sequence of such distinct components has a Hausdorff limit that is a nondegenerate continuum, necessarily in $\partial D\cap\partial V$: near any other possible limit point, the intersection is locally connected with a connected relative neighborhood, so cannot meet all those components. But a nondegenerate continuum on the Jordan boundary contains an arc and, being on the polygonal boundary also, contains a straight subarc away from all polygon vertices. At an interior point of this subarc the two sets are locally half-disks, giving the same contradiction. The finiteness property applies also after intersecting with any closed square. For any point in a component, the component of the intersection with a small closed square centered there is a relative neighborhood within the original component: by boundary bumping, all other pieces of the same original component near the center would have to reach the square rim, and there are only finitely many such pieces, each compact and missing the point. Here boundary bumping is the elementary continuum fact that a component of a proper closed subset of a compact connected space meets its relative boundary (otherwise separate it from that boundary by a relatively clopen neighborhood in the subset). This proves local connectedness. A locally connected compact metric continuum is path connected. Taking the finitely many relevant tiles gives the assertion.

Consequently, in the absence of a white crossing there is a path in the **open complement** of $U$ across the other pair of sides in $D$. For example, pull back by a square chart and approximate the closed white set from outside by the union of grid squares meeting it. If arbitrarily fine approximants have a connected crossing, compactness gives the forbidden continuum. Otherwise the elementary grid duality, with corner contacts allowed on the closed side and edge connections on the complementary side, gives the desired path through squares disjoint from the white set. Its image is compact and has positive distance from $U$.

Use a plane homeomorphism carrying $[0,1]^2$ to $D=RQ$ with vertical sides the white targets. For each configuration with no white crossing, its strict black path can thus be pushed slightly away from the vertical sides and extended a little beyond the horizontal sides, still avoiding the closed white set, by small chart perturbations. Only finitely many configurations in a bounded neighborhood matter. Hence for all sufficiently small $h>0$ the same extension, say within $[3h,1-3h]\times[-3h,1+3h]$ between the horizontal sides of this rectangle, works for each failing configuration. Meanwhile every original white crossing gives one of the easier rectangle $[h,1-h]\times[-h,1+h]$ by restriction.

Approximate the image of $[2h,1-2h]\times[-2h,1+2h]$ by a general-position polygonal disk tracking its four arcs within $o(h)$ in chart coordinates. Such approximations follow by polygonal Jordan approximation with marked points, or by following the four sides in narrow disjoint open strips away from their corner neighborhoods and joining inside the latter. Small generic perturbations are harmless. The margins ensure, by taking subpaths, that every white success still crosses this disk and every white failure has a strict black crossing of it. Thus **the entire Boolean function agrees**, simultaneously on all configurations, not just with high probability. The polygonal bounds apply with $c_0,C_0$ fixed in terms of $Q$. Its boundary may be taken within arbitrarily small absolute distance of the original boundary at this fixed mesh; hence the collar estimate transfers as well. This completes the proof.
