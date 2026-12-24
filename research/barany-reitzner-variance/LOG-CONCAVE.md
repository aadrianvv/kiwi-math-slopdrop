# Sharp fluctuations of random polytopes from arbitrary log-concave densities

**Research draft. Proposed proof, pending independent review.**

Let $d\ge2$, and let $\mu$ be a probability measure on $\mathbb R^d$ with a full-dimensional log-concave density $f$. Set
$$
 v(x)=\inf_{H\ni x}\mu(H),\qquad W(t)=\{v\le t\},\qquad
 w(t)=\mu(W(t)),\qquad m=nw(1/n),
$$
where $H$ runs over closed halfspaces. Let $P$ be the convex hull of either $n$ independent samples from $\mu$, or a Poisson process of intensity measure $n\mu$. Count all nonempty $i$-faces by $f_i(P)$, including the body itself if it has dimension $i$; take zero counts for an empty hull.

**Theorem.** With $q=\lfloor d/2\rfloor$, put
$$
 Y=\big(n(1-\mu(P)), f_0(P),\ldots,f_{q-1}(P)\big),\qquad
 \Sigma=\operatorname{Cov}(Y).
$$
Uniformly over the densities in question, in either model, for $n$ sufficiently large depending only on $d$,
$$
 c_d m I\preceq \Sigma\preceq C_d m I,\qquad
 \Sigma^{-1/2}(Y-\mathbb E Y)\ \xrightarrow{\rm law}\ N(0,I).
 \tag{1}
$$
Also $\operatorname{Var} f_i(P)\asymp_d m$ for every $0\le i<d$. There is a Kolmogorov error bound $C_d m^{-c_d}$ on every unit projection of (1), and on every exactly standardized individual face count. The constants may change between occurrences. Here $m\to\infty$ uniformly, and convergence holds even along sequences $\mu=\mu_n$. Only the independent face coordinates are retained in the vector because of Dehn–Sommerville on full-dimensional simplicial hulls.

The volume-type statistic here is **missing probability**, not missing Lebesgue volume on an unbounded support. We do not assert normal limits for general intrinsic volumes. The result strengthens the uniform-body variance and normal approximation statements in the companions [Uniform central limit theorems for random polytopes in arbitrary convex bodies](UNIFORM-CLT.md) (U) and [Covariances of intrinsic volumes and face counts of random polytopes](COVARIANCE.md) (C). We use the positive operator from U §2, the elementary dependency-graph bounds of U §6 and the circuit construction of C §1; the needed forms are specified below.

For context, see [Bárány et al. on wet parts for arbitrary probability distributions](https://doi.org/10.5802/ahl.44) and [Pafis–Pandis on variance lower bounds for rotationally invariant log-concave random polytopes](https://arxiv.org/abs/2608.21663). Related recent results include [Pafis on economic coverings](https://arxiv.org/abs/2611.29013), [Giannopoulos–Pafis on wet-part doubling](https://arxiv.org/abs/2611.29020), and [Pafis on expectations, moments and tails under wet-part doubling](https://arxiv.org/abs/2612.01179). We do not claim the covering or doubling principles themselves as new. We give independent proofs of the estimates needed here, including a degree bound for the **whole** covering sets after imposing a lower depth cutoff.

All implicit constants below depend only on $d$, unless a moment order is indicated. We write $B$ for the Euclidean unit ball. Take the upper semicontinuous representative of $f$, and use $\Omega=\operatorname{int}\{f>0\}$, a full-measure open convex set. On $\Omega$ the density is continuous and positive. The mass of a halfspace is continuous in its unit normal and threshold by dominated convergence. Thus $v$ is continuous, by minimization over directions, and is positive on $\Omega$. In each direction the threshold for mass $0<t<1$ is unique, since the projection of $\Omega$ is an interval with positive mass in every open subinterval, and it depends continuously on the direction by bracketing. For $0<t<1$ a halfspace of mass $\le t$ can be enlarged to mass $t$.

## 1. Charts for halfspaces and depth

We first give an affine normalization. In suitable coordinates a log-concave probability density $g$ satisfies
$$
 c\le g\le C\quad\text{on }B,\qquad
 g(z)\le C e^{-c|z|}\quad\text{everywhere}.
 \tag{2}
$$
Indeed its maximum $A$ is finite and attained. To recall the reasons: a closed positive superlevel set with interior is bounded by integrability and convexity, and a ball with a positive lower bound together with log-concavity at midpoints gives an upper bound for $g$ everywhere by integrating over half-size balls. The level $\{g\ge A/e\}$ has interior by interpolation from a maximizer. Put it between $2B$ and $2dB$ by John's theorem, transforming the density and maximum together. The sets $\{g\ge A e^{-s}\}$, $s\ge1$, lie in the $s$-fold enlargement of the first level about a maximizer by log-concavity. This yields an exponential upper bound with prefactor $C A$ and $A\asymp1$ by integration. In particular (2) holds on a slightly larger ball as well.

For a halfspace $H$ of mass $t$ apply (2) to the conditional density in $H$. Write the affine map **from** the chart as $T_H z=o_H+A_H z$, $J_H=|\det A_H|$, and
$$
 F_H(z)=J_H f(T_H z)/t.
$$
Thus $F_H$ is defined on the whole space, and (2) holds for $F_H{\bf1}_{T_H^{-1}H}$. Rotate coordinates so $T_H^{-1}H=\{s\ge-h\}$ where $s$ is the last coordinate and $h\ge1$. There is a fixed $t_0>0$ such that for $0<t\le t_0$,
$$
 h\le C,\qquad
 -\log F_H(z)\ge c|z|-C-C(-h-s)_+.
 \tag{3}
$$
Use $-\log 0=+\infty$. If $h$ is larger than a sufficiently large fixed constant $R$, every ray at length $R$ is still in the conditional halfspace, where (2) bounds $F_H$ by $C e^{-cR}$. By convexity of $-\log F_H$ along each ray and its bounded value at zero, the exponential tail then holds globally. This contradicts $\int F_H=1/t$ for small $t$. For $s<-h$, apply convexity on the segment from zero to $z$ at the point $(h/|s|)z$ on the halfspace boundary, using (2). The resulting lower bound is $c|z|-C|s|/h$, giving (3).

We need a global depth bound even at points far out in a conditional tail. There are constants $C,\gamma>0$ such that
$$
 v(T_H z)\le Ct\, F_H(z)^\gamma\qquad(T_H z\in H\cap\Omega).
 \tag{4}
$$
Write $\phi=-\log F_H$ in this chart and take a supporting affine minorant $\ell$ at $z$, available in the open domain. The halfspace test is
$$
 \ell(y)+B_0(s_y+h)\ge\phi(z)
$$
where $s_y$ is the last coordinate of $y$ and $B_0$ exceeds the last constant of (3). It contains $z$. On its part outside the conditional halfspace, average (3) and $\phi(y)\ge\phi(z)+B_0(-s_y-h)$ to get $\phi(y)\ge c'|y|-C+\phi(z)/2$. On its part inside use $\phi(y)\ge\phi(z)-B_0(s_y+h)$ from the test, this time with a sufficiently small positive weight $\gamma$ and (3) with weight $1-\gamma$. Since $h\le C$ and $\phi(z)\ge-C$, both parts satisfy $\phi(y)\ge c'|y|-C+\gamma\phi(z)$. Integration proves (4), even if the test is the entire space, in which case the bound is trivial after integration. Supporting inequalities apply on $\Omega$; other points need not be integrated.

For $x\in\Omega$ define the centrally symmetric open body
$$
 D_x=\{y:x\pm y\in\Omega,\ f(x\pm y)>e^{-1}f(x)\}.
$$
Then
$$
 f(x)|D_x|\asymp v(x).
 \tag{5}
$$
Any halfspace through $x$ contains half the translated body, proving one side. For the other, normalize $x=0$ and $B\subset D_x\subset 2dB$ by a slightly shrunk John ellipsoid. Put $\phi=-\log(f/f(0))$. For $R=4d^2$ the directions $u$ for which $Ru$ is in the closed set $\{\phi\le1\}$ cannot have zero in their convex hull. Otherwise among at most $d+1$ such directions representing zero there is a coefficient at least $1/(d+1)$; hence both $Ru$ and $-(R/d)u$ lie in that set for the corresponding direction. Taking segments toward zero gives a radius $R/d$ in the closure of $D_x$, impossible. A separating halfspace through zero now contains no such direction (any halfspace works if there are none). Inside this halfspace $\phi(y)\ge |y|/R$ at $|y|>R$ by convexity. At $|y|\le R$ use $\phi(y)\ge-|y|$ by comparing to the opposite unit point with $\phi<1$. Integration gives the desired upper bound.

## 2. A covering with controlled deep overlap

Call $T_H(\tfrac14 B)$ the core of a halfspace of mass $t$. Two charts will be called comparable if the two affine changes of coordinates between them have linear norms and translation lengths bounded by a dimensional constant. We use the following two criteria.

* For equal masses, intersecting cores imply comparable charts. At a common point $x$, in either chart, all displacements of length at most $1/2$ stay in the central ball with densities bounded above and below. Evaluating the two densities at $x$ shows the determinants are comparable. For each such displacement in the first chart, one of its two signs at $x$ belongs to the second halfspace. In the second chart the density there is still bounded below by a constant, so the exponential bound (2) gives bounded distance from its center. This bounds the change of linear coordinates, and the shared point gives a translation bound. Interchange the roles for the inverse.
* For masses in $[t,2t]$, intersection of mass at least $t/2$ also implies comparability. By (2), in each chart a fixed large ball misses less than $t/8$ mass of that halfspace. Thus the two physical ellipsoids given by these balls intersect in a set of mass at least $t/4$ **inside both halfspaces**. By the upper density bound there, this intersection has volume bounded below in both charts. In the second chart the first ball pulls back to an ellipsoid of widths given by a constant times the singular values of $A_{H_2}^{-1}A_{H_1}$. Any small width bounds its intersection volume with the fixed ball by a constant times that width. This gives a lower singular value bound, and switching charts gives the upper bound. Translation lengths are then bounded by intersection.

Fix one normalized chart per halfspace at the relevant mass; no measurability of this choice will be needed. Choose a maximal disjoint family of cores at mass $t\le t_0/2$, with centers indexed by $i=1,\ldots,J$. A finite greedy choice suffices since each has mass $\gtrsim t$ and lies in $W(t)$. Use $T_i(z)=o_i+A_i z$, $J_i,F_i$ for the corresponding chart, determinant and density. For each $i$ let $E_i$ be the relative closure in $\Omega$ of the union of $H\cap\Omega$ over all mass-$t$ halfspaces with core meeting core $i$. Each $E_i$ is relatively closed, and every halfspace of mass $\le t$ has its restriction to $\Omega$ contained in one $E_i$. On $E_i$, writing $z=T_i^{-1}x$, we have
$$
 F_i(z)\le C e^{-c|z|},\qquad
 v(x)\le Ct F_i(z)^\gamma.
 \tag{6}
$$
Indeed, before closure these follow from comparability, (2) and (4) on the corresponding halfspace. Continuity passes them to the closure. Hence $\mu(E_i)\le Ct$ and
$$
 J\asymp w(t)/t.
 \tag{7}
$$
This is a containment cover by sets, not an assertion that a halfspace contains every cap assigned to a given set.

We also get
$$
 w(2t)\le C w(t),\qquad w(\lambda t)\le C\lambda^C w(t)\quad(\lambda\ge1).
 \tag{8}
$$
In fact, consider all halfspaces of mass $2t$, and for each use the parallel sub-halfspace of mass $t$. Its chart is comparable to that of the larger one by the second criterion and to a selected chart by the first. Thus the larger halfspaces, grouped by selected chart, still satisfy the exponential density bound of (6), so their union has measure at most $CJt$. Iterate, using $w(t)\ge t$ for $0<t\le1$ to absorb the range past fixed $t_0/2$ (set $w(t)=1$ for $t\ge1$).

For $0<\beta\le1$, join two sets if they meet at a point of depth $>\beta t$. The maximum closed neighborhood size satisfies
$$
 D\le C\beta^{-A}
 \tag{9}
$$
for some $A=A_d\ge1$. To see this, if $x\in E_i$ is such a point, (6) gives $|z|\le C\log(2/\beta)$ and $c\beta^C\le F_i(z)\le C$. Moreover
$$
 A_i^{-1}D_x\ \subseteq\ C\log(2/\beta) B.
 \tag{10}
$$
First suppose $x$ belongs to a halfspace used to construct $E_i$. For any $y\in D_x$ one of $x\pm y$ belongs to that halfspace and has density at least $e^{-1} f(x)$. In its own chart (2) gives the logarithmic bound, and the charts are comparable. At a limit point every fixed $y\in D_x$ satisfies the same strict defining conditions for all approximating points sufficiently close, so the bound persists.

By (5), the volume of $A_i^{-1}D_x$ is at least $c\beta$. A symmetric convex body of this volume inside the ball (10) contains a ball of radius $c\beta/\log^{d-1}(2/\beta)$: bound its volume by its minimum width times the area of a largest possible perpendicular projection. If $E_j$ meets $E_i$ at $x$, comparing the two containments for this same $D_x$ bounds both changes of linear coordinates by $C\beta^{-C}$. Their translations have the same type of bound because the chart coordinates of $x$ are bounded. Consequently in chart $i$ each neighboring core is contained in a ball of radius $C\beta^{-C}$ and has volume $\ge c\beta^C$. Disjointness proves (9). In contrast to just a bound on multiplicity at one point, (9) counts all neighbors.

Two more uniform facts will be useful:
$$
 w(t)\le C t^\epsilon,\qquad w(t)/t\ \gtrsim\ \log\log(1/t)
 \tag{11}
$$
for small $t$ and some $\epsilon>0$. For the upper bound use (2) for the full probability density and $\phi=-\log(f/\sup f)$. The set $K_s=\{\phi\le s\}$ for $s\ge1$ contains $B$ and has volume $O((1+s)^d)$; the complement has mass $O(e^{-s/2})$ for $s\ge1$, by the level estimate proving (2). In $K_s$ the wet points at mass $t$ belong to Lebesgue caps of volume at most $Ct e^s$. Use the classical uniform-body wet-part upper bound $C a^{2/(d+1)}$ at relative cap volume $a$ ([Bárány, Theorem 6.3](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=6)), multiply by $|K_s|$ and the bounded density, and take $s=\frac12\log(1/t)$. This gives e.g. $\epsilon=1/[3(d+1)]$.

For the lower bound, assign each directional mass-$t$ halfspace to a selected chart with intersecting core, with the selected halfspaces assigned to themselves. Connect selected indices whenever two of their assigned halfspaces intersect in mass at least $t/2$. This graph is connected: the directional halfspaces depend continuously in measure on direction, and along any path of directions one can take a finite chain with successive overlaps of that size. Here $d\ge2$ matters. Adjacent charts have comparable coordinates by the two criteria above. In a single fixed selected chart, all mass-$t$ cutting planes therefore have distance at most $C^J$ from zero: compose at most $J$ bounded affine changes and use $h\le C$ from (3). The $2d$ coordinate tails of mass $t$ in that chart leave at least $1-2dt$ probability in a box of radius $C^J$. But (3) bounds the ambient density in that box by $t C\exp(C^{J+1})$. Thus $1-2dt\le t\exp(C_1^{J+1})$ for a dimensional $C_1>1$. Apply (7). This argument needs no fixed support or common tail profile across the measures.

## 3. An operator and a tuple estimate with density

Write $R_t(x,y)$ for the indicator of sharing a halfspace of mass at most $t$. Use the same letter for integration of that kernel against $\mu$, and put $V_t=R_t{\bf1}$. These relations are measurable by minimizing required cap mass over directions, as for $v$. We show
$$
 \|(t/v)^\delta R_t g\|_{L^2(\mu)}
 \le C t\|g\|_{L^2(\mu)}
 \tag{12}
$$
for some $\delta>0$ and all $t>0$.

We specify the Lebesgue input. For a convex body $K$, write $R^K_s,v_K$ for the same definitions with ordinary Lebesgue volume on $K$ and integration over $K$. The operator argument of U §2, in particular its pointwise domination (8) by a bounded positive kernel, gives
$$
 \|(s/v_K)^\delta R_s^K g\|_{L^2(K)}\le C s\|g\|_{L^2(K)}
 \tag{13}
$$
for $0<s\le 2^{-d-1}|K|$ by rescaling. Take $\delta<1/(d+1)$, decreasing it as needed. For larger $s$, use $R_s^K|g|\le |K|^{1/2}\|g\|_2$ and $\int_K(|K|/v_K)^{2\delta}\le C|K|$ by the classical wet-part upper bound, to obtain (13) as well.

Here is the transfer. By affine change write $f=e^{-\phi}$ with $\sup f=1$, so $\phi\ge0$. Put $K_r=\{\phi\le r\}$. If a halfspace $H$ has mass at most $t$ and $a=\min_H\phi<\infty$, then
$$
 |H\cap K_r|\le C t e^a(1+r-a)^d\qquad(r\ge a).
 \tag{14}
$$
The minimum exists by compactness of sublevels. At $a+1$ the bound follows from density; for larger levels contract towards a minimizing point, using convexity.

Partition into $S_i=\{i\le\phi<i+1\}$ for integers $i\ge0$. Fix $i,j$, put $l=|i-j|$, $r=\max(i,j)+1$. For $x\in S_i,y\in S_j$ sharing $H$ of mass at most $t$, (14) gives
$$
 |H\cap K_r|\le s:=C t\, e^{\min(i,j)}(1+l)^d .
$$
Indeed $a\le\min(i,j)+1$ and an exponential absorbs the additional polynomial in $\min(i,j)+1-a$. The analogous estimate for a minimum-mass cap at $x$ gives $v_{K_r}(x)\le C v(x)e^i(1+l)^d$. Consequently $t/v(x)\le C e^l s/v_{K_r}(x)$. For $g_j=g{\bf1}_{S_j}$ apply (13) to $|g_j|$ on $K_r$, using $f\le e^{-j}$ in the integral and the density bounds on the two layers. This yields
$$
 \|{\bf1}_{S_i}(t/v)^\delta R_t g_j\|_{L^2(\mu)}
 \le C e^{\delta l} e^{-i/2} e^{-j} s e^{j/2}\|g_j\|_{L^2(\mu)}
 \le C t (1+l)^d e^{-(1/2-\delta)l}\|g_j\|_{L^2(\mu)}.
$$
The last convolution sequence is summable, proving (12). In particular, with $0<u\le t$, the support of the kernel and Cauchy–Schwarz give
$$
 \int_{W(u)} \big[(V_t/t)^2+V_t/t\big]\,d\mu
 \le C (u/t)^\delta w(t).
 \tag{15}
$$

For $1\le p\le d$ the product measure of ordered $p$-tuples contained in some halfspace of mass at most $t$ is at most
$$
 C t^{p-1} w(t);
 \quad\text{if that halfspace must also contain fixed }x,\ 
 C t^{p-1} V_t(x).
 \tag{16}
$$
For $p=1$ this is immediate. Otherwise change the last vector to the barycenter $z$ (inverse Jacobian $p^d$). It is in the same halfspace, so the allowed set of barycenters is the one in the corresponding $p=1$ estimate. At a fixed $z$ put $b=\min_i\phi(y_i)$, $D=\max_i\phi(y_i)-b$, $L=\lfloor D\rfloor$. Convexity gives
$$
 \phi(z)\le \tfrac1p\sum_i\phi(y_i),\qquad
 \phi(z)-L-1\le b\le\phi(z).
$$
Also
$$
 \frac{\prod_i f(y_i)}{f(z)}
 \le \exp\!\left[-(p-1)b-\frac{p-1}{p}D\right],
$$
since $\sum_i\phi(y_i)\ge p b+D$. Group by $L$ and $j=\lfloor b\rfloor$, with at most $L+3$ possible $j$ at a given $z,L$. All the points belong to $K_r$ with $r=j+L+2$, and by (14) their common halfspace cuts volume $\le C t e^j(1+L)^d$ there, since its minimum potential is at most $j+1$. The symmetric body $D'= (K_r-z)\cap(z-K_r)$ has volume at most twice this by symmetry through $z$. Each $y_i$ belongs to $z+(p-1)D'$: its reflection after contraction by $1/(p-1)$ is the average of the others. Thus the Lebesgue volume available for the first $p-1$ points is at most
$[C t e^j(1+L)^d]^{p-1}$; the body bounding these points depends only on $z,L,j$, not on the witnessing halfspace. Multiplying by the density estimate cancels the exponential in $j$, and the exponential decay in $L$ absorbs all polynomials. Integrating $f(z)$ proves (16).

## 4. Lower bounds in the presence of tails

At $t=1/n$, start with the disjoint cores of §2. We construct tests with $O(t)$ exclusion mass at each index. Work in a selected chart $T_i$, with last coordinate $s$ and horizontal coordinates $x'$. For a sufficiently small fixed $\lambda>0$ use as exclusion set the union of the $2(d-1)$ halfspaces
$$
 s\pm\lambda x'_j\ \ge\ -1,\qquad 1\le j\le d-1.
 \tag{17}
$$
In this union $(-h-s)_+\le \lambda |x'|$ since $h\ge1$. Thus (3) gives $F_i(z)\le C e^{-c'|z|}$ and the entire exclusion set has mass $O(t)$. Every point outside satisfies $s<-1$ and $|x'|\le C|s|$.

Use $d$ anchor neighborhoods and a free region strictly within the core, as in C §§1–3. Explicitly, center the anchor neighborhoods at the vertices of a fixed horizontal $(d-1)$-simplex centered at zero, inside $\frac18 B$. The free region is $|x'|<a,\ \eta<s<b$, for sufficiently small dimensional $a,b$ and then sufficiently small $\eta>0$. The anchor neighborhoods have radius $\eta/C$ with large fixed $C$. Each box has mass comparable to $t$ by (2). The base simplex of the anchors projects onto a set containing a disk of fixed positive radius about zero. Every segment joining a free point to a point outside (17) crosses the anchor simplex in relative interior. Indeed the negative signed height of the outside point relative to the base graph is comparable to $|s|$, since the slope and intercept of that graph are $O(\eta)$. The positive signed height of a free point is at most $b+O(\eta)$. The crossing thus has horizontal norm $\le a+C'(b+\eta)$ with a fixed constant, so the claimed choice is possible.

The exclusion sets may extend arbitrarily far. Join indices by a directed edge $i\to j$ if the exclusion set at $i$ meets any box of $j\ne i$. The outdegree is bounded: whichever halfspace of (17) hits a box contains a fixed fraction in volume of the other core, since the boxes lie in a strictly smaller concentric ball in its own chart. Thus it contains at least $ct$ mass of that core by (2). The cores are disjoint and (17) has mass $\le Ct$. The underlying undirected graph has bounded average degree, also on every induced subgraph, so retain an independent set of size $\gtrsim m$ by (7) and greedy deletion of a minimum-degree vertex and its neighbors.

Call a retained test active if each anchor neighborhood has one point, the free region has $d+1$ points, there are no others in (17), and the total count $N$ is at least $2d+2$. By the mass bounds, the multinomial or Poisson formula and the exponential lower-tail bound for $N$, the probability at each index is bounded below by a dimensional constant. Conditional on the labeled memberships in all boxes and exclusion sets and on all locations other than the free points of active tests, the active groups are independent; each consists of independent points with density proportional to $F_i$ on its free region. Here one can first condition on $N$ and randomly label Poisson points. The independent-set choice makes all other memberships constant in each such box.

As in C §1, the upper piece $T$ is the hull of anchors and free points; the lower piece is the hull without those free points. They meet in the base simplex and their union is the full hull by the segment condition. Hence when one free group varies, the change in the mass coordinate of $Y$ is the change in $-\int_T F_i$, since $nt=1$, and the face changes are those of $T$; all facets other than the two copies of the base persist across the gluing, almost surely. Thus the conditional vector is a fixed vector plus a sum of independent local contributions.

We verify the conditional lower bound uniformly over densities. On a neighborhood of the core, $F_i$ is bounded above and away from zero and is equicontinuous: $\log F_i$ is concave and bounded on $B$, so its slopes on the half ball are bounded by comparison along lines. If for arbitrarily small $\eta$ there were no uniform positive covariance lower bound for the local vector, take $\eta\to0$, anchor displacements tending to zero, $F_i$ converging uniformly on the half ball along a subsequence, and unit coefficients tending to a unit vector with variances tending to zero. This compactness step is justified by the stated bounds and Arzelà–Ascoli. The limiting free density is strictly positive throughout $|x'|<a,\ 0<s<b$. Under Lebesgue integration over the fixed cylinder, densities converge with their normalizers and indicators almost everywhere. At generic configurations face counts are locally constant, and the integrals over $T$ converge by uniform convergence and continuity of convex hulls (the boundaries of the full-dimensional limiting hulls are null). All terms are bounded, so a limiting nonzero linear combination is constant almost surely and hence at every generic configuration by continuity.

Take a single apex $(0,s)$ and $d$ further free points generic strictly inside the pyramid on the fixed base, for each $0<s<b$. The face vector is fixed and these pyramids strictly increase with $s$, so their positive-density masses strictly increase. Thus the mass coefficient must vanish. The triangular circuit changes of C §1 force all retained face coefficients to vanish as well. Specifically for each $1\le l\le q$, the $d+1$ free labels in a horizontal plane can have Radon classes of sizes $l,d+1-l$ by taking complementary centered simplices. Perturbing one height to either side gives the two upper triangulations, omitting in turn each member of one or the other class. With generic positions all mixed supporting tests stay fixed. This leaves the lower face counts unchanged below dimension $l-1$ and changes $f_{l-1}$ by one. For $l=1$ this subdivides a simplex at an interior point, changing every individual face count. This last test also gives positive conditional variance for each single face coordinate omitted from $Y$. The contradiction proves a uniform positive lower bound for suitably fixed small $\eta$. Taking expected conditional variances and using the number of retained tests proves
$$
 \Sigma\succeq c m I,\qquad \operatorname{Var} f_i(P)\ge c m\quad(0\le i<d)
 \tag{18}
$$
in both models.

## 5. The shallow contribution and local scores

Work with the vector $F=(n[1-\mu(P)], f_0(P),\ldots,f_{d-1}(P))$. Let $D_xF$ be the change upon inserting $x$ into the Poisson sample, keeping the same $n$ in the scaling. For $m^{-1}\le b\le1$ we claim
$$
 n\int_{W(b/n)}\mathbb E|D_x F|^2\,d\mu(x)\le C m b^\delta,
 \qquad
 n\int\mathbb E|D_x F|^2\,d\mu(x)\le C m.
 \tag{19}
$$
Condition on a total count $n/2\le N\le2n$. General position holds almost surely. Let $H_j(x)$ count facets visible from $x$ whose outward halfspace mass is in $(t_j/2,t_j]$, $t_j=2^j/n$, $j\ge0$, including all smaller masses for $j=0$. Then
$$
 |D_xF|\le C\sum_j (1+nt_j)H_j(x).
$$
Indeed the added mass lies in the union of pyramids over visible facets, each within its outward halfspace. Each lost face belongs to a visible facet, and every new facet joins $x$ to a ridge bordering a visible facet (the normal is a positive combination of the two old normals there). Each visible simplex has only $d$ ridges and each new simplex a bounded number of faces.

For $t=t_j$ expand the conditional square of $H_j(x)$ over ordered pairs of defining $d$-subsets with overlap $l$. Their number is $O(n^{2d-l})$. For fixed defining points and $x$, the exterior sides must be those containing $x$. All remaining points must miss the interiors of these halfspaces, costing at most $C e^{-cnt}$ since for $j\ge1$ at least one has mass $>t/2$; for $j=0$ adjust the constant. If $l<d$, apply (16) to the first $d$ labels and separately to the fresh $d-l$ labels, ignoring the shared ones in the second test. These restrictions cost at most $C t^{2d-l-2}V_t(x)^2$. For the diagonal $l=d$ one test costs at most $C t^{d-1}V_t(x)$. Hence by (15)
$$
 \int_{W(b/n)}\mathbb E[H_j(x)^2\mid N]\,d\mu(x)
 \le C (1+nt)^{2d}e^{-cnt}\,(b/(nt))^\delta w(t).
$$
Omit the depth factor when integrating over the entire space by (15) with $u=t$ and the support of $V_t$. With (8), summing square roots with the weights $1+nt_j$ now proves (19) for these counts. Other counts contribute exponentially little, since $|D_xF|\le C(n+(1+N)^d)$ and $b\ge1/m\ge1/n$.

Let $\mathcal H$ record the process outside $W(b/n)$. The Poisson variance inequality on the independent shallow process and on the full process gives
$$
 \|F-\mathbb E_{\rm Pois}(F\mid\mathcal H)\|_{2,\rm Pois}
 \le C\sqrt m\, b^{\delta/2},\qquad
 \|\operatorname{Cov}_{\rm Pois}(F)\|\le C m.
 \tag{20}
$$
One proof of the inequality used here is to approximate the restricted process by $J'$ independent trials, each absent or placing a point with the conditional law of the region, with success probability its mean count divided by $J'$. Apply Efron–Stein with deletion as predictor and let $J'\to\infty$. Given the count the locations already have the required law, and all fixed count moments converge, justifying the passage under the polynomial bounds.

Now put $L=C_0\log m$, $\tau=L/n$, where $C_0$ will be sufficiently large. For large $n$, $1\le L$ and $\tau\le t_0/2$ by (11) and $m\le n$. Use a point $o$ as origin in the central ball of the full-density normalization (2), e.g. its center. Except on an event of probability $O(e^{-cn})$ in either model it is interior to the hull: hit small balls about $\pm e_i/2$ in that chart. For each $d$-tuple with linearly independent positions relative to $o$ take its halfspace exterior to $o$ and test emptiness of its strict exterior. On the interior event these define exactly the facets. Give it the following scores:

* For the first coordinate use $n$ times the $\mu$-mass beyond the facet plane inside the cone from $o$ through the simplex. These pieces partition the missing mass up to null sets by radial projection, including for unbounded support.
* For $f_i$ use the local weight in C (9). Equivalently, with tuple vectors $y_1,\ldots,y_d$ relative to $o$, average over uniform unit $c$ the number of subsets $I$ of size $i+1$ for which the coefficients of $c$ in this basis are nonnegative on the complement of $I$. This counts each face exactly once in the sum: at its dual face in the polar of $P-o$, the tested facet is the maximizing vertex for the objective $c$ just when those signs hold, by the active inequalities. Ties have zero spherical measure.

Keep only exterior masses $\le\tau$, and write $F^0$ for the resulting sum. It is a function of the restriction to $W(\tau)$. In both models
$$
 \|F-F^0\|_2\le C m^{-2}.
 \tag{21}
$$
For detail, for $t=2^j\tau$, $j\ge1$, let $J_t$ count empty exterior tuples with mass in $(t/2,t]$. The same expansion as above now uses the unrestricted version of (16), since the sides are determined by $o$ and the tuples. For $n/2\le N\le2n$,
$$
 \mathbb E[J_t^2\mid N]\le C e^{-cnt}
 \left(\sum_{l=0}^{d-1} n^{2d-l} t^{2d-l-2}w(t)^2+n^d t^{d-1}w(t)\right).
$$
Use (8), so $w(t)\le C (nt)^C m/n$. Each tuple scores at most $C(1+nt)$. Sum the square roots times this bound to obtain (21) by large enough $C_0$; the exceptional interior and count events are exponentially small with polynomial moment bounds as above. The construction on degenerate tuples can simply give score zero.

## 6. Projecting before using the dependency graph

Apply §2 at $t=\tau$. Assign each retained exterior halfspace to the first $E_i$ containing its intersection with $\Omega$, and group the scores as $F^0=\sum_i Z_i$. This is a measurable rule: $E_i$ is relatively closed and if containment fails there is a rational point in the open complement in $\Omega$ strictly inside the offending halfspace. This uses openness of $\Omega$ even at points on the bounding plane. Each $Z_i$ uses only samples in $E_i$, since this includes the tuple and its emptiness test, and samples are almost surely in $\Omega$.

Set
$$
 b=m^{-1/(32A)},\qquad G_i=\mathbb E_{\rm Pois}(Z_i\mid\mathcal H),\qquad G=\sum_i G_i ,
$$
using $A\ge1$ from (9). Use the version integrating out shallow points against their independent Poisson law inside each $E_i$. Thus $G_i$ uses only samples in $E_i\setminus W(b/n)$ and $G$ is a deterministic function of the wet restriction to $W(\tau)$ evaluable also for binomial samples. In fact each retained tuple and each of its tests is within the wet restriction. By (20), (21) and contraction of conditional expectation,
$$
 \|F-G\|_{2,\rm Pois}\le C\sqrt m\, b^{\delta/2}+C m^{-2}.
 \tag{22}
$$
There is a Poisson dependency graph joining sets meeting above depth $b/n$: two disjoint groups with no joining edges use disjoint Poisson restrictions, hence are independent. By (7)–(9) and the Poisson count bound of mean $O(L)$ on each $E_i$,
$$
 J\le C m(1+L)^C,\qquad D\le C(L/b)^A,\qquad
 \max_i\|G_i\|_{4,\rm Pois}\le C(1+L)^C .
 \tag{23}
$$
The last bound uses conditional Jensen and at most the $d$-th power of the count many tuples, each scoring $O(1+L)$.

Take any unit linear combination of the coordinates retained in $Y$, or any single face count, and use a subscript $a$ for the corresponding scalar. By (18), (20) and (22),
$\sigma^2=\operatorname{Var}_{\rm Pois}G_a\asymp m$
uniformly over those choices, where here $G_a$ denotes the scalar combination of the **sum**. Let $S=(G_a-\mathbb E_{\rm Pois}G_a)/\sigma$. The elementary scalar graph estimate U (19), for $J$ centered summands of a variance-one sum with maximal fourth norm $u$ and maximum closed neighborhood size $D$, is
$$
 d_{\rm W}(S,Z)\le C[JD^2u^3+(JD^3)^{1/2}u^2],\qquad
 |\mathbb E S^4-3|\le C JD^3u^4
$$
for a standard normal $Z$ and the Wasserstein distance on $1$-Lipschitz tests. In our normalized Poisson sum $u\le C m^{-1/2}(1+L)^C$ and $D\le C m^{1/32}(1+L)^C$. Consequently
$$
 d_{\rm K}(S,Z)\le C m^{-1/8},\qquad \mathbb E_{\rm Pois} S^4\le C ,
 \tag{24}
$$
using $d_{\rm W}\le C m^{-1/4}$ and upper and lower linear ramps of width $m^{-1/8}$ for half-line indicators in the Kolmogorov distance.

## 7. Binomial transfer and standardization

For integer $n$, let $p=w(\tau)\le C m^{-\epsilon/2}$ by (11), $L=C_0\log m$ and $m\le n$. The likelihood ratio of binomial against Poisson on the restriction to $W(\tau)$, as a function of its count $h$, is
$$
 D'(h)=\frac{\mathbb P\{\operatorname{Pois}(n(1-p))=n-h\}}
             {\mathbb P\{\operatorname{Pois}(n)=n\}} .
$$
It is zero if $h>n$. Stirling at the numerator's mode gives $0\le D'\le 1+C(p+1/n)$. As $\mathbb E_{\rm Pois}D'=1$, $\mathbb E_{\rm Pois}(D'-1)^2\le C(p+1/n)$. Hence (24) transfers with additional distributional error $O(\sqrt{p+1/n})$, and by Cauchy–Schwarz
$$
 |\mathbb E_{\rm bin}S|+|\mathbb E_{\rm bin}S^2-1|\le C\sqrt{p+1/n}.
$$
Both $F^0,G$ are functions of the wet restriction. Thus the Poisson $L^2$ bound on $F^0-G$ from (21), (22) transfers by the bounded likelihood ratio, and (21) gives the bound (22) also in the binomial model. In particular all variances in question are $O(m)$, completing the two-sided estimates.

In either model, $U=(F_a-\mathbb E_{\rm Pois}G_a)/\sigma$ satisfies
$$
 \|U-S\|_2\le C(b^{\delta/2}+m^{-2}),\qquad
 |\mathbb E U|+|\operatorname{sd}(U)-1|\le C(b^{\delta/2}+m^{-2}+\sqrt{p+1/n}).
$$
For the Poisson model the transfer term may be omitted and $n$ need not be integral. Exact standardization of $U$ therefore changes it by at most the last order in $L^2$. Use Chebyshev at the square root of that order, the bounded normal density and (24). This yields a uniform power bound $C m^{-c_d}$ for the Kolmogorov distance of the exactly standardized scalar from normal. Finally for a unit direction $a$ of (1), take the scalar coefficient vector proportional to $\Sigma^{-1/2}a$ and of norm one. Its exactly standardized statistic is the desired projection. Cramér–Wold proves (1) for every sequence of densities, as claimed.

