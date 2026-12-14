# Rare long routes and the lengths of SIRSN subnetworks

Research draft; not externally reviewed.

D. Aldous, [*Scale-invariant random spatial networks*](https://emis.de/ft/43138#page=38), EJP **19** (2014), paper 15, §8.4.3, **Open Problems 8 and 9**, asks under what extra assumptions, if any, the following properties hold:
$$
\mathbb E\sup_{i\ge1}\operatorname{len}R(0,U_i)<\infty,
\qquad
\mathbb E\operatorname{len}\operatorname{span}(Z_1,\ldots,Z_k)\sim\ell k .
\tag{1}
$$
Here $U_i$ are iid uniform in the unit disk, $Z_i$ iid uniform in a square of area $k$, $\ell$ is the SIRSN edge intensity at city intensity one, and span denotes the union of the prescribed routes. The [2012 preprint](https://arxiv.org/pdf/1204.0817#page=50), Problems 34–35, asks for the second conclusion unconditionally. We show **neither conclusion follows from the axioms**. We also give sufficient conditions, not a classification of all extra assumptions.

In fact the two questions behave differently. Write $D_1$ for the random route length between fixed points one unit apart, and $W_k$ for the length of the span in the area-$k$ square.

* The first assertion can fail even with $\mathbb E e^{aD_1}<\infty$ for every $a>0$, and deterministic local bounds on major-road length. A sufficient condition in terms of major-road moments and spatial range is given in §2.
* The second assertion holds if $t^4\mathbb P(D_1>t)\to0$, in particular under a finite fourth moment. It always holds for the contribution in and near the sampling square. The only possible obstruction is lack of uniform integrability of the distant contribution.
* Universally $\mathbb E W_k=o(k^{5/2})$. There are SIRSNs with $\mathbb E W_k\asymp k^{3/2}$, and the little-$o$ bound cannot be improved to $O(k^{5/2}\omega(k))$ for any prescribed positive $\omega(k)\to0$.

## 1. Bounded endpoints and remote excursions

Write $E_r=E(\infty,r)$ as in the source; its length intensity is $p(1)/r$. We may take any countable sample of iid uniform points in a fixed bounded set, independently of the hierarchy or route randomness in an explicit construction, or with the prescribed finite-dimensional distributions in general. For the latter formulation use the coupled space-time Poisson sample in the source: the cities arriving in that set, in time order, are iid uniform. If also using the origin, the major-road length estimates still apply to the routes from it to iid cities: use instead the first Poisson arrival in a bounded window as a random origin, and subsequent arrivals in the unit disk about it as the $U_i$ after translation. The conditional location law and translation invariance give the required joint distribution. When using bounds on major roads centered at this random origin, its original position can be taken in a fixed unit window.

Almost surely **all** the routes joining sample points in a fixed bounded disk stay in some common bounded disk, with no moment bound on its radius assumed. Indeed take a larger concentric circle at distance more than 1 from the endpoint disk and with finitely many intersections with $E_1$. Such radii exist almost surely by integrating the intersection count over a unit interval of radii, bounded by the local length of $E_1$ by the one-dimensional coarea inequality (or by summing on disjoint straight road pieces). Every excursion outside this circle has two distinct intersection points on it. Between any fixed two such points all routes using them must agree, by route compatibility. There are finitely many pairs and each used subroute is bounded. This proves the assertion. It is not a bound on the total length of all routes near their endpoints.

## 2. A sufficient condition for the first question

Assume for some $p>2$ the length of $E_1$ in a unit square has finite $p$th moment. Assume also the spatial range $H$ of all the sampled routes in the first question, i.e. the maximum of 1 and the supremum of distances from the origin of their points, has finite $q$th moment for some $q>p/(p-1)$. Then the first assertion of (1) holds.

To see this use the random-origin realization of §1. At each dyadic scale $s>0$ the route portions with minimum distance from their endpoints in $[s,2s)$ are in $E_{s/2}$. They are contained in two radius-$2s$ disks about the endpoints. For $s\le1$ cover a fixed bounded window containing these disks by $O(s^{-2})$ squares of side comparable to $s$. Each disk meets only a bounded number of squares, and in each the $L^p$ norm of the $E_{s/2}$ length is $O(s)$ by scaling and the unit-window assumption. The expected maximum of these lengths is $O(s^{1-2/p})$, by bounding its $p$th power by the sum of the $p$th powers. This gives a summable bound for the expected supremum of the route lengths contributed at all small scales, using simplicity.

At $s>1$ a bounded number of such squares suffices, and a contribution implies $H\ge s$. By Hölder the corresponding expectation is at most $C s\mathbb P(H\ge s)^{1-1/p}$, summable by the condition on $q$. This proves the sufficient condition. In particular only control of the **range** of the whole family, not a prior bound on its road length, is used at the large scales. Deterministic bounded stretch is of course another sufficient condition for both questions.

## 3. A general reduction for the second question

Work first in a fixed unit square $Q$ with an infinite sequence of iid uniform cities and compatible prescribed routes. Write $V_k$ for the length of the span of the first $k$ cities. By scaling $W_k$ has law $\sqrt k\,V_k$. Let $B_k$ be the length of this span at distance greater than 1 from $Q$. We show
$$
\mathbb E V_k=\ell\sqrt k+o(\sqrt k)+\mathbb E B_k.
\tag{2}
$$

For the length inside $Q$, a rate-$\lambda$ Poisson sample restricted to $Q$ has mean internal span length asymptotic to $\ell\sqrt\lambda$ as $\lambda\to\infty$. The upper bound follows by including the whole-plane rate-$\lambda$ sample. For the lower bound scale to the rate-one process in a square of side $\sqrt\lambda$, and count only unit tiles at distance at least $M$ from its boundary. In each tile use just the routes between cities in its $M$-enlargement and count their length inside the tile. The common mean tends to $\ell$ as $M\to\infty$ by stationarity and monotone convergence, since every whole-plane city pair is eventually included. First send $\lambda\to\infty$, then $M\to\infty$, and undo the scaling.

This transfers to the fixed-$k$ sample by monotonicity of the route union. For the upper estimate use an independent Poisson index $N$ of mean $(1+\tau)k$ in the iid sequence: the expected length at index $N$ is at least $\mathbb P(N\ge k)$ times the expected length at $k$. For the lower estimate use mean $(1-\tau)k$ and discard the event $N>k$, costing $o(1)$ in expectation since conditional on $N$ the total expected length is at most $C N^2\mathbb E D_1$ by the sum over pairs. Send $\tau\downarrow0$. This argument for the upper estimate applies also in a surrounding window. In particular the length in the exterior strip of width $1/\sqrt k$ has expectation $O(1)$ by the whole-plane intensity bound. Farther away, the shell of distances $[s,2s]$ for $1/\sqrt k\le s\le1$ has area $O(s)$ and all its route portions lie in $E_{s/2}$ using the coupled sample of §1. Its expected length is $O(1)$. Summing dyadically proves (2).

The variables $B_k$ are almost surely bounded **as $k$ varies** on this coupling: use the common spatial bound in §1 and local finiteness of $E_{1/2}$. Hence $B_k/\sqrt k\to0$ almost surely. By (2) the second assertion of (1) holds exactly when $B_k/\sqrt k$ is uniformly integrable. This explains why bounded excursions for a typical realization are not sufficient.

For each $T\ge2$,
$$
\mathbb E B_k
\le C T+C k^2\,\mathbb E\big[D_1\,1_{\{D_1>T/\sqrt2\}}\big].
\tag{3}
$$
Indeed, the dyadic shells up to distance $T$ now have area $O(s^2)$ and cost $O(s)$ each, for a sum $O(T)$. For the rest use the sum over all pairs. A route reaching that far has length greater than $T$, and conditional on a pair's separation $d$ its length has law $d D_1$, with $d\le\sqrt2$. This gives (3). Taking fixed $T$, dividing by $k^2$ and then sending $T\to\infty$ gives the universal little-$o$ bound stated above. If $t^4\mathbb P(D_1>t)\to0$, then $\mathbb E[D_1 1_{\{D_1>t\}}]=o(t^{-3})$ by integration. Take $T=\delta\sqrt k$ for any fixed $\delta>0$ in (3), divide by $\sqrt k$ and let $\delta\downarrow0$. This gives the second sufficient condition.

## 4. A family with narrow exceptional distance intervals

Use the paired-tree hierarchy of [the construction for Open Problem 7](PROOF.md), including the two compatible tree lifts; the underlying finite geometry is that of [Bikeev–Kupavskii–Turevskii](https://arxiv.org/pdf/2508.16875#page=5). For any pair of ordinary points let $T$ be its finest common triangle. Use the coordinates
$$
C=(0,0),\quad M=(m,0),\quad A=(m,m),\quad B=(m,-m)
$$
in $T$, with $C$ the right vertex and $M$ the midpoint of the opposite side. Call the color of $CM$ the median color, the opposite color the leg color. Each of the two tree arcs joining the lifts has length at most $C' m$ by the anchor estimate (1) in that construction. Normally use the median color, whose route has length at most $C''d$ for separation $d$.

Take any positive nonincreasing summable sequence $(b_j)_{j\ge12}$ with $b_j\le1/8$. Instead choose the **leg color** when
$$
 2^{-j}<d/m<(1+b_j)2^{-j}
 \quad\text{for some }j\ge12 .
\tag{4}
$$
This criterion is symmetric and similarity equivariant. As in §3 of [the traffic construction](TRAFFIC.md), either choice is compatible across all pairs: opposite-color routes have disjoint interiors, and same-color paths coincide between meetings in their tree. The closed-submesh and sampled-network bounds in §§2–4 of [the paired-tree construction](PROOF.md) hold for arbitrary such choices, including deterministic upper bounds for the local length of $E_1$. Thus it remains only to check finite mean route length.

For a fixed pair and a fixed $j$, the possible median lengths $m$ in (4) belong to an interval with endpoint ratio $1+b_j<\sqrt2$. The set of median lengths is a geometric progression of ratio $\sqrt2$ with uniform logarithmic phase. There is a candidate with probability at most $C b_j$. Conditional on the phase and rotation, the probability of being separated by a median at this level is at most $C d/m\le C 2^{-j}$ by the uniform mesh shift, since the pair midpoint must be within distance $d$ of the median in its triangle. Thus for every nondecreasing nonnegative function $\Phi$,
$$
\mathbb E\Phi(D_1)\le \Phi(C)+C\sum_{j\ge12} b_j2^{-j}\Phi(C 2^j)
\tag{5}
$$
for an absolute $C$. This proves finite mean, strictly greater than 1 by the random orientation. Hence this is a full SIRSN.

A geometric fact will quantify the cost of the exceptions. If the endpoints lie on opposite sides very close to the median near longitudinal coordinate $3m/4$, say with longitudinal coordinates in $[0.7m,0.8m]$ and transverse coordinates of absolute value below $0.05m$, their leg-color route contains the whole segment from $C$ to $P=(m/2,m/2)$. Indeed the upper point lies in the subtriangle with vertices $P,M,N=(m/2,0)$ and the lower point in its reflection. The leg-color boundary in the upper subtriangle lies on $PM$. The tree path from its lift to $C$ must include $PC$: it can be joined inside the subtriangle to its anchor on $PM$, and then along $MP$ and $PC$, the latter segment meeting the subtriangle only at $P$. The lower arc goes analogously via the other leg, and the two can meet only at $C$ because the median apart from $C$ is of opposite color. Thus the exceptional route has length at least $m/\sqrt2$.

## 5. The supremum from a fixed city

Center the unit disk at the origin. For each sufficiently large $j$ choose the unique level with median length $m_j$ such that
$$
\lambda_j=2^{-j}m_j\in[1/8,\sqrt2/8).
$$
Conditional on phase and rotation the origin lies, with probability at least $c/m_j$, in a triangle at that level whose coordinates for the origin have longitudinal component in $[0.74m_j,0.76m_j]$ and absolute transverse component at most $1/200$. This follows by the area fraction in a triangle of area $m_j^2$. Call this event $A_j$.

On $A_j$, there is an open set of points in the unit disk on the opposite side of the median from the origin, at distances strictly between $\lambda_j$ and $(1+b_j)\lambda_j$ from it: take a short angular interval around the normal pointing across the median. Both points satisfy the geometry at the end of §4 and $T$ is their finest common triangle. The infinite iid sample hits this open set almost surely conditional on the hierarchy. Therefore
$$
\mathbb P\big(\sup_i\operatorname{len}R(0,U_i)\ge c\,2^j\big)
\ge c'2^{-j}
$$
for every sufficiently large $j$, independently of the size of the positive widths $b_j$. Integration over disjoint dyadic intervals gives infinite expected supremum. In particular take $b_j=\exp(-4^j)$ in (5) for finite exponential moments of every order. More generally the widths can be made small enough for any prescribed finite-valued nondecreasing moment function in (5).

## 6. The growth of expected span length

For the same family we have, as $k\to\infty$,
$$
\mathbb E W_k\asymp k+\sqrt k\sum_{j\ge12}\min(1,k^2 b_j).
\tag{6}
$$
Work first with $V_k$ in the unit square centered at the origin.

**Lower bound.** Take the same events $A_j$ as in §5 for its center. Conditional on such a hierarchy, for any ordered pair of independent sample points there is a subevent of probability at least $c b_j$ forcing the long route in §4. Take the first point in a disk of radius $1/100$ centered $\lambda_j/2$ above the square center along the seam normal. Take the second point in an angular sector of half-width $1/20$ about the downward normal from the first point, between distances $\lambda_j$ and $(1+b_j)\lambda_j$. These regions fit in the square for every orientation, lie on opposite sides of the median, and meet the geometric conditions of §4 for large $j$. Their joint volume is bounded below as stated. For either fixed point the possible locations of the other have area at most $C b_j$, just by the annulus bound.

Count successful pairs using the first half of the sample as possible first points, the second half as possible second points. The count $Z$ has conditional mean at least $c k^2 b_j$ and conditional second moment at most $C(k^2 b_j+k^4 b_j^2)$: distinct tests are independent for disjoint pairs, and for one shared point use the annulus bound twice conditional on that point. By Cauchy–Schwarz, conditional success probability is at least $c\min(1,k^2 b_j)$. Consequently
$$
\mathbb P(V_k\ge c_1 2^j)\ge c_2\,2^{-j}\min(1,k^2 b_j).
$$
Integrating the tail over successive dyadic intervals gives the sum in (6) for the unit-square length, up to bounded initial terms. This needs no independence across levels. For the other lower bound use (2), or just the nearest-neighbor lower bound for connected networks.

**Upper bound.** All length in any fixed bounded window has expectation $O(\sqrt k)$ by the whole-plane comparison of §3. Nonexceptional routes stay in a fixed enlargement of the square by their bounded stretch. So do all routes with $m$ below a fixed large constant. At a coarser level with median length $m$, the union of **all** exceptional routes whose finest common triangle is at this level has length $O(m)$ outside a fixed enlargement, deterministically. To verify this, use both endpoint chains of anchors up to the common triangle as in §2 of [the paired-tree construction](PROOF.md). Their combined walks contain the tree arcs, since finite-tree arcs are contained in the walks and middle parts stabilize. All fine portions at scales below 1 stay within bounded distance of the square. At a scale $s\ge1$ only boundedly many triangles of that scale meet the square, each with a bounded number of parent-child anchor segments of length $O(s)$ across both colors. The sum over geometric scales up to the common triangle is $O(m)$, not multiplied by the number of tested pairs.

Conditional on phase and rotation, for any pair to be separated at this level a median must meet the square, an event of shift probability at most $C/m$. Independently, the iid cities must have some pair in a distance slot
$$
(m2^{-j},(1+b_j)m2^{-j}),\qquad m2^{-j}<\sqrt2 .
$$
For each pair the probability is bounded by the annulus area $C b_j(m2^{-j})^2$. For $m\in[2^l,2^{l+1})$ and $l\ge12$, the indicated indices satisfy $j\ge l$, and monotonicity of $b_j$ makes the sum over these slots $O(b_l)$. The expected remote contribution at that level is therefore at most
$$
 C m\,(C/m)\min(1,C k^2 b_l).
$$
There are only boundedly many levels per band. Summation gives the reverse bound in (6) after scaling.

Taking $b_j=j^{-2}$ makes the sum in (6) of order $k$, giving $\mathbb E W_k\asymp k^{3/2}$ instead of linear growth. Finally, given any positive $\omega(k)\to0$, choose a rapidly increasing sequence $k_l$ with $\omega(k_l)<2^{-2l}$ and $2^{-l}k_l^2\ge2$. Form successive blocks of widths $b_j=k_l^{-2}$, each repeated $\lfloor 2^{-l} k_l^2\rfloor$ times. They are nonincreasing and summable, starting with $k_1$ sufficiently large. At $k=k_l$ the sum in (6) is at least $2^{-l-1}k_l^2$, proving that no prescribed improvement of the universal little-$o$ bound is possible.

