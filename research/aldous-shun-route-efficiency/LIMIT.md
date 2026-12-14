# Exact leading limits via directed Poisson patches

Research draft. Proposed proof, not externally reviewed.

The [main argument](PROOF.md) determines the high-budget power for the Aldous–Shun frontier. Here we prove that the normalized cost has a limit, with a variational characterization. The same method applies to the distinct average-case **maximum-stretch** problem of [Aldous–Lando](https://arxiv.org/abs/1404.2653), whose average is over input samples, not over routes.

## 1. Two costs and two constants

In both problems allow Steiner junctions. Write
$$
D_{\rm mean}(h)=\inf\{L(G):R(G)\le h^2\},\qquad
D_{\rm hard}(h)=\Psi^{\rm ave}(1+h^2).
$$
The first infimum uses the stationary rate-one Poisson model and the supremum of distance-conditioned means as in [the main argument](PROOF.md). For the second, use the $n\to\infty$ limit of the expected minimum network length divided by $n$ on $n$ iid uniform cities in a square of area $n$, subject to **every** pair having stretch at most $1+h^2$. The existence at fixed $h>0$ is in Aldous–Lando §2. We give the transfer in both directions for this finite-sample definition, without needing their infinite-volume identification. The stationary Poisson hard constraint yields the same leading limit.

**Theorem.** For $i={\rm mean},{\rm hard}$ there are constants $0<c_{\rm mean}\le c_{\rm hard}<\infty$ such that
$$
\lim_{h\downarrow0} h^{3/2}D_i(h)=c_i .
\tag{1}
$$
In particular
$$
R_{\rm opt}(L)\sim(c_{\rm mean}/L)^{4/3},\qquad
\Psi^{\rm ave}(1+\epsilon)\sim c_{\rm hard}\epsilon^{-3/4}.
$$
The constants are specified in (3) below, not evaluated numerically. No leading constant for deterministic worst configurations is asserted.

For $0<a<A$, $H>0$ and $K>0$, take a rate-one Poisson process in the square $Q=[0,K]^2$ in coordinates $(t,u)$. For every ordered pair $x,y$ with
$$
a\le T=t_y-t_x\le A,\qquad |v|=|(u_y-u_x)/T|\le H,
$$
assign a directed route, the graph of an absolutely continuous function $u(t)$ from $x$ to $y$ in $Q$ with square-integrable derivative. These assignments may be random and jointly dependent. Put
$$
E(x,y)=\frac{1}{2T}\int_{t_x}^{t_y}(u'(t)-v)^2\,dt ,
\qquad
\Lambda=\int_0^K \#\{\text{distinct route heights at }t\}\,dt .
\tag{2}
$$
Thus the cost counts shared horizontal length only once. In the hard version require $E\le1$ simultaneously for all these pairs almost surely. In the mean version require $\mathbb E\sum f(x,y) E(x,y)\le\int f(x,y)\,dx\,dy$ for every nonnegative Borel $f$ supported on the eligible pairs. The sum is over eligible pairs. Equivalently the two-point conditional mean of $E$ is at most 1 almost everywhere. Let $\theta_i(a,A,H,K)$ be the infimum of $\mathbb E\Lambda/K^2$ under the indicated requirement. Direct chords are always feasible. Then
$$
\boxed{\displaystyle
c_i=\sup_{0<a<A<\infty}\ \inf_{H>0}\
       \liminf_{K\to\infty}\frac{\pi}{2H}\theta_i(a,A,H,K).}
\tag{3}
$$
We will call the right side $C_i$. In particular no exchange of these extrema and limits is implicit.

## 2. Auxiliary networks and tails

For a rate-one Poisson process a hard spanner of stretch $1+e$, $0<e<1$, and density $O(e^{-3/4})$ is available by the middle-third splitting proof in [the auxiliary-network argument](GAP.md), §1. It is an ordinary graph. For clarity, use width $w=\sqrt\delta$ with $\delta=c\sqrt e$, include all chords below $1/w$, and longer chords only if no city projects onto their middle third with transverse offset at most $w$. Otherwise split there. Child distances are at most $3/4$ of the parent distance $D$, and the multiplicative cost of each split is at most $1+Cw^2/D^2$. The geometric sum along any recursion branch is $O(\delta^2)$ in relative excess. Long edges have inclusion probability $\exp(-2Dw/3)$ under the two-city law, giving density $O(w^{-3})$. To transfer any stationary hard network of finite density $L$ to the finite-sample model, take the cities in a square of area $(1+\tau)n$ and clip the network with the perimeter as in [the main argument](PROOF.md), §5. If there are at least $n$ cities choose $n$ uniformly without replacement, retaining the others as auxiliary vertices. Scale back to area $n$. On the exceptional Poisson lower tail use an independent uniform sample and the complete graph, with expected cost $o(n)$. Both branches give the required iid sample. The expected normalized cost is at most $\sqrt{1+\tau}\,L+o(1)$, and $\tau>0$ is arbitrary. In particular both costs in (1) are $O(h^{-3/2})$.

Here are two ways to dispose of the large-distance tail when building a network at parameter $h$.

* **Mean constraint.** Given any $\zeta>0$, for all small $h$ there is an auxiliary network of density at most $\zeta h^{-3/2}$ with mean relative excess at most $h^2$ for all separations at least $A_0 h^{-1/2}$, where $A_0$ depends only on $\zeta$. Use exactly §1 of [the auxiliary-network argument](GAP.md) with $\beta=h$. Take the constant $b$ large enough that the $bh$-skeleton costs at most $(\zeta/2)h^{-3/2}$, and the marking probability $f$ small enough to spend the same on the marked spanner with excess $h^2/4$. The estimate there is $h^2/4+C_{b,f}h^2 h^{-1/2}/s$ at separation $s\ge6h^{-1/2}$. This use does not depend on the crossing comparison of that note.
* **Hard constraint.** Suppose all pairs below $D_0=A_0 h^{-1/2}$ already have routes with stretch at most $1+h^2$. For any fixed $\zeta\in(0,1)$, make the middle-third test above only at $D\ge D_0$, with width $w=c\sqrt\zeta\,hD_0$. Stop the recursion at shorter pairs using the available routes. The same geometric sum shows total stretch at most $1+(1+\zeta)h^2$ for small $c$, since the initial relative error $h^2$ is multiplied by at most $1+C c^2\zeta h^2$. The density added is at most
$$
C\int_{D_0}^\infty D^2 e^{-2Dw/3}\,dD
=C h^{-3/2}\int_{A_0}^\infty t^2 e^{-(2c/3)\sqrt\zeta\, A_0t}\,dt .
$$
Thus it is at most $\zeta h^{-3/2}$ for large $A_0$.

For either constraint, buying all edges of length at most $2a h^{-1/2}$ costs $O(a^3 h^{-3/2})$. All auxiliary graph constructions here are locally finite by the corresponding length and segment-hit integrals.

## 3. Extraction: area-preserving rescaling

Fix $a,A$ and a sequence $h_j\downarrow0$ realizing
$$
\ell=\liminf_{h\downarrow0}h^{3/2}D_i(h).
$$
First consider the mean constraint. Use stationary networks satisfying it with normalized costs tending to $\ell$, where normalization multiplies the density by $h_j^{3/2}$. Randomly rotate to make the laws isotropic. The mean condition now holds at almost every **vector** displacement, by stationarity and (1) of the main argument. Use any $B>2$, $U>1$, $H>1$ and $K>1$, fixed during passage to the limit. Write $h=h_j$ and view $Q$ in the physical plane under
$$
F_h(t,u)=(h^{-1/2}t,h^{1/2}u).
\tag{4}
$$
Area and the Poisson law are preserved. For an eligible pair its physical length is $D=h^{-1/2}T\sqrt{1+h^2v^2}$. Use a route of relative excess $h^2 Z$ within $h^2/j$ of the infimum, removing cycles. In particular for every nonnegative test function on eligible pairs
$$
\mathbb E\sum f(x,y) Z(x,y)\le(1+1/j)\int f(x,y)\,dx\,dy .
\tag{5}
$$
One may choose near-minimizing paths measurably, e.g. by enumeration of finite edge paths in the locally finite network.

Replace by a straight chord any route with $Z>B$ or with first endpoint within distance $M=C A(1+H+\sqrt B)$ of the boundary of $Q$ in the pulled-back coordinates. All remaining routes lie inside $Q$: their physical ellipses have transverse radius $O(\sqrt B\,h D)$ and their chord angle to the horizontal is at most $Hh$. The transformed coordinate excursions are at most $M$ for sufficiently large absolute $C$ and small $h$. Reset $Z$ to zero on the replacement routes, preserving (5).

Count the horizontal length of the union of pulled-back paths with multiplicity one, namely the integral of the number of distinct heights where the union meets a vertical line. Denote it by $\Lambda_j$, even though individual paths need not yet be directed. For finite polygonal paths this is the sum of absolute horizontal projections over elementary segments counted only once. We claim
$$
\limsup_j\frac{\mathbb E\Lambda_j}{K^2}
\le \frac{2(H+U)}{\pi}\ell
   + C H A^3\left(B^{-1}+ B/U^2+M/K\right).
\tag{6}
$$
Here and below the constant $C$ in this estimate is absolute. Indeed, the expected number of eligible pairs per unit area is at most $\int_a^A 2HT\,dT\le H A^2$. Each replaced chord contributes at most $A$ horizontal length. The high-excess replacements use (5) and Markov's inequality, and the boundary replacements use the fraction at most $4M/K$ of possible first endpoints.

For the other paths, the unoriented edges of the original network making angle at most $(H+U)h$ with the horizontal have mean physical length in $F_h Q$ at most $2(H+U)h/\pi$ times its area and the original density, by isotropy. Their pulled-back horizontal lengths are at most $\sqrt h$ times their physical lengths. This gives the first term of (6), without paying for route multiplicities. On any remaining segment of a nonreplaced path the oriented unit tangent differs from the chord direction by at least $cUh$, since the chord angle is at most $Hh$. The integrated squared difference is $2h^2 Z D$ by the projection identity. Thus these steep parts cost at most $C AB/U^2$ horizontal length even if charged separately for every path. This proves (6).

**Hard constraint, finite-sample definition.** Instead take $n_j$ so large that the finite expected optimum realizes the requisite normalized costs up to $o(1)$ and $n_j h_j\to\infty$. Use near-optimal finite networks with stretch at most $1+(1+1/j)h_j^2$, which permits the countable approximations of [the finite argument](FINITE.md), §3. Independently of these networks, rotate $F_h Q$ uniformly about its center and place this center uniformly in the square of area $n_j$ trimmed by a margin $2K/\sqrt h$ on all sides. Its interior area is $(1-o(1))n_j$. The city process pulled back to $Q$ converges to rate-one Poisson: the count is binomial with parameters $n_j,K^2/n_j$ and, conditionally, the points are iid uniform. Its second factorial density is at most one. Every chosen route has $Z\le1+o(1)$, so there is no high-excess loss. The narrow-angle estimate just used still holds with factor $1+o(1)$: for a fixed point of a network edge and fixed rotation, the area of eligible centers bringing that point into the patch is at most $K^2$; the angular restriction holds for a fraction $2(H+U)h/\pi$ of rotations. Integrate along the network, average over the samples, and divide by the trimmed area. This gives (6) in this case too. If starting with a stationary hard network instead, the preceding isotropic calculation applies directly, with the pathwise constraint.

## 4. Directed compactness and preservation of sharing

Parametrize each chosen path at constant physical speed over $q\in[0,1]$. Write $(t_j(q),u_j(q))$ for its pulled-back coordinates, $T_j,v_j$ for the chord data, and
$$
w_j=\sqrt{h_j}\,\text{physical route length}
=T_j\sqrt{1+h_j^2v_j^2}(1+h_j^2 Z_j).
$$
Then $0\le w_j-T_j=O_{A,B,H}(h_j^2)$ and almost everywhere
$$
\dot t_j^2+h_j^2\dot u_j^2=w_j^2,\qquad
\int_0^1\dot u_j^2\,dq
 \le 2w_j\,(w_j-T_j)/h_j^2.
\tag{7}
$$
This follows by integrating $(w_j-\dot t_j)(w_j+\dot t_j)$ and using $\dot t_j\le w_j$. The longitudinal coordinates are uniformly Lipschitz and the transverse ones uniformly $1/2$-Hölder by Cauchy–Schwarz. Also $\int(w_j-\dot t_j)=w_j-T_j$, hence in any uniform limit $t(q)=t_x+qT$.

To pass to a joint limit, order the finitely many cities by first coordinate, record the eligible ordered pairs and the paths in the space of continuous curves with uniform norm. Counts are tight, and for bounded counts the coordinate and path bounds give compactness by Arzelà–Ascoli. Equivalently use the countable disjoint union of finite products indexed by the counts and eligible sets. This is a Polish space. Take a weakly convergent subsequence and a Skorokhod representation with almost sure convergence. The limiting points have the desired Poisson law; eligibility boundaries and coordinate ties have probability zero, so the path lists agree eventually under this coupling.

The limits are directed graphs. By weak lower semicontinuity of the squared derivative norm under uniform convergence with the bound (7), their actions satisfy
$$
\begin{aligned}
E(x,y)&=\frac1{2T^2}\int_0^1\dot u(q)^2\,dq-\frac{v^2}{2}\\
&\le\liminf_j\left(\frac{w_j(w_j-T_j)}{h_j^2 T_j^2}-\frac{v_j^2}{2}\right)
=\liminf_j Z_j .
\end{aligned}
\tag{8}
$$
For the last equality expand $w_j/T_j$ using bounded $v_j,Z_j$. The hard constraint follows at once. In the mean case apply Fatou to bounded nonnegative continuous tests of the endpoints in (5), restricted to eligible pairs, and then use domination of the resulting finite Borel measures. This gives exactly the mean constraint in (2).

The shared cost also has the required lower semicontinuity:
$$
\Lambda\le\liminf_j \Lambda_j .
\tag{9}
$$
At any abscissa $t$ other than the finitely many route endpoints, every distinct limiting height is approximated by a height on the corresponding prelimit path at that same abscissa. Indeed, the limiting longitudinal coordinate is strictly increasing, so the intermediate value theorem and uniform convergence give the claim, even with prelimit backtracking. The distinct heights are separated for this fixed $t$, and hence the number of heights is lower semicontinuous there. Integrate by Fatou. This argument uses only the union, not the sum of the lengths of its possibly coincident paths.

Taking expectations and applying (6) gives the same right side there as an upper bound on $\theta_i(a,A,H,K)$. Multiply by $\pi/(2H)$, take $\liminf_{K\to\infty}$, then the infimum over $H$ (in particular take $H\to\infty$ with $U,B$ fixed), then let $U\to\infty$ and $B\to\infty$. This proves
$$
C_i\le\liminf_{h\downarrow0} h^{3/2}D_i(h).
\tag{10}
$$

## 5. Polygonal approximation with common segments

For the reverse inequality start with a feasible finite-patch law in (2). Approximate each path by linear interpolation at its endpoints and at the points of a **common** longitudinal mesh of size $d$ with a uniform offset in $[0,d)$. Convexity of the square and Jensen's inequality preserve feasibility and do not increase the individual actions. The expected shared horizontal length of the resulting polygonal network is at most $\mathbb E\Lambda+o(1)$ as $d\downarrow0$.

Here are details because separate approximation of the individual curves would not suffice. Condition on a finite realization with $m$ paths. Mesh intervals touching some path endpoint have total length at most $4md$ and cost at most $4m^2d$. In each other mesh interval $[t,t+d]$ the active paths are fixed. The number of distinct interpolated segments is at most the number of distinct heights at $t$, plus the number of pairs of paths agreeing at $t$ but not at $t+d$. In each class agreeing at the left endpoint, each extra distinct right height contributes at least one such pair. The average over offsets of $d$ times the sum of left-end counts is at most $\Lambda$ when keeping only these full intervals. For two paths let $F$ be their agreement set within their common domain. Their averaged extra contribution is at most
$$
\int_{\mathbb R}|1_F(t)-1_F(t+d)|\,dt=o(1)
$$
by $L^1$ continuity of translations. Sum over the finite pairs. For removal of the conditioning, horizontal costs are bounded by $Am$, with $m$ at most the square of a Poisson count. This proves the claimed approximation. The expected sum of vertical variations is finite as well, since for each path
$$
\int |u'|\le T\big(H+\sqrt{2E(x,y)}\big)
$$
and either constraint bounds the expected sum of actions by the expected number of pairs.

Map the polygonal network by $F_h$ in (4). Its expected physical length times $\sqrt h$ is at most $\mathbb E\Lambda+o_d(1)+O_{a,A,H,K}(h)$, counting overlapped segments only once: the excess over horizontal length in this scaling is bounded by $h$ times the sum of vertical variations. For every path its physical relative excess is **at most** $h^2 E(x,y)$, not merely asymptotic to it. In fact $z\mapsto\sqrt{1+h^2 z^2}$ has second derivative at most $h^2$. Expand at the mean slope $v$, integrate and cancel the linear term. Dividing by $T\sqrt{1+h^2 v^2}$ yields the assertion. This argument needs no sup-norm derivative bound.

## 6. Reassembly in all directions at a new scale

Fix $\zeta>0$ small. In §2 choose the large-distance cutoff $A_0$ accordingly, set $A=2A_0$, and choose $0<a<A_0/2$ small. Fix any $H>0$ and use a patch law with expected normalized cost arbitrarily close to $\theta_i(a,A,H,K)$. For all sufficiently small $h$, take
$$
m_h=\left\lceil \frac{\pi}{2\arctan(hH)}\right\rceil
$$
equally spaced unoriented directions. For each, tile the plane by copies of $F_h Q$ in its frame, with a uniform shift independent of the rate-one Poisson cities. In each tile use the polygonal patch law **conditionally on the actual pulled-back city set**. This is possible by regular conditional distributions on the finite-configuration and continuous-path spaces above; the pulled-back cities have exactly the required law. The extra randomness can be independent across tiles and directions given the cities and shifts. Thus there is a jointly stationary construction even though all the directions serve the same city process. The density of the patch networks combined, multiplied by $h^{3/2}$, is at most
$$
h m_h\left(\theta_i(a,A,H,K)+\text{arbitrarily small error}+O_{a,A,H,K}(h)\right).
\tag{11}
$$
Here the error includes first the approximation to the infimum and then the common-mesh error divided by $K^2$.

Assign each city pair of physical distance $s\in[2a h^{-1/2}, A_0 h^{-1/2}]$ to its nearest direction, reversing the ordering if needed so the longitudinal displacement is positive. Then the pulled-back slope satisfies $|v|\le H$, and $T=\sqrt h\,s\cos(\text{angle})\in[a,A]$. If both cities are in the same assigned tile, their path meets the hard or mean requirement by §5. For the mean statement, conditional on the shift the two-point excess measure on any eligible subset inside a tile is dominated by $h^2$ times the two-point intensity measure, by (2), the unit Jacobian of (4), and the patch law. Restricting to the assigned pairs is a deterministic endpoint test given the shifts. Additional available routes only decrease the excess.

Buy direct chords for pairs in this distance band crossing their assigned tile boundary. The probability of this event over shifts is at most $A(1+H)/K$, by bounding the two coordinate displacements in the pulled-back square. Pair integration gives extra density at most $C A^4(1+H) h^{-3/2}/K$. Buy all the short chords and apply the appropriate tail construction of §2. Thus for the mean constraint we have $R\le h^2$, and for the hard constraint stretch at most $1+(1+\zeta)h^2$. In the latter case apply the clipping and sampling transfer of §2 to get the same cost bound on the finite-sample limit.

Now take $h\downarrow0$ with all patch parameters fixed, using $hm_h\to\pi/(2H)$. Send the approximation error to zero and take a liminf in $K$, then the infimum over $H$. We obtain for both costs
$$
\limsup_{h\downarrow0} h^{3/2} D_i(\sqrt{1+\zeta}\,h)
\le C_i+C a^3+\zeta .
$$
Here monotonicity permits the relaxed parameter also for the mean constraint. Let $a\downarrow0$ and then $\zeta\downarrow0$, changing variables on the left. With (10) this proves (1) and (3). For the stationary hard constraint the extraction in §3 and the reassembly itself give the same conclusion. If translation ergodicity is required, use ergodic decomposition: the Poisson city marginal is ergodic so it is unchanged in almost every component, the hard constraint holds almost surely in almost every component, and densities average.

Finally (5) of [the main argument](PROOF.md) gives $c_{\rm mean}>0$. The ordering $c_{\rm mean}\le c_{\rm hard}$ follows from the directed problems or the stationary hard formulation. Inverting the mean asymptotic gives the asserted equivalent for $R_{\rm opt}$ (or sandwich between $h$ with $D_{\rm mean}(h)$ just above and below $L$). No attainment of any cost infimum is needed.

