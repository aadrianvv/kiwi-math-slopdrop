# A mixed continuous–lattice Gaussian law for arbitrary random polytopes

Research manuscript. The theorem has had an independent mathematical read; it is not a peer-reviewed or Lean-verified result.

## Statement

Let $d\ge 2$ be fixed, $K\subset\mathbb R^d$ a convex body of volume one,
and $P$ the convex hull of either $n$ independent uniform points of $K$ or
a homogeneous Poisson process of intensity $n$ on $K$. Put
$$
 r=\lfloor d/2\rfloor,\quad
 X=\big(n(1-|P|),f_0(P),\ldots,f_{r-1}(P)\big),\quad
 \mu=\mathbb EX,\quad \Sigma=\operatorname{Cov} X .
$$
A cap is $K$ intersected with a closed halfspace. Write $v(x)$ for the
least volume of a cap containing $x$, $W(t)=\{x\in K:v(x)\le t\}$,
$w(t)=|W(t)|$, and $m=nw(1/n)$. Use the ordinary face counts on
lower-dimensional hulls and zeros on the empty hull. Let $R$ round only
the last $r$ coordinates to the nearest integers.

**Theorem.** There are dimension-only constants $c,C,\eta>0$ such that,
for all sufficiently large $n$, in both models,
$$
 c m I\preceq\Sigma\preceq C m I,\qquad
 d_{\rm TV}\big(\mathcal L(X),\mathcal L(R Z)\big)\le C m^{-\eta},
 \qquad Z\sim N(\mu,\Sigma).
 \tag{1}
$$
In particular the scaled missed volume alone has a Gaussian approximation
in total variation, without rounding. All bounds are uniform even if $K$
changes with $n$. We do not assert a pointwise local limit estimate at
each atom relative to its Gaussian mass, or an optimal power.

A full-dimensional sample hull is almost surely simplicial.
The Dehn–Sommerville equations express the remaining face counts as affine
functions of the first $r$ (the first $r$ nonconstant $h$-entries depend
unitriangularly on them, and $h_i=h_{d-i}$). Thus one can apply the
corresponding affine map **after** rounding to approximate all face counts
jointly, with an additional exponentially small error for a deficient
Poisson sample. In particular no further covariance directions disappear
at the wet-part scale. We make no exact finite-intensity singularity claim
when the random hull is allowed to have smaller dimension.

## Source and novelty boundary

The ordinary scalar CLT for binomial volume is
[Vu, Conjecture 1.1 (2005)](https://arxiv.org/pdf/math/0503559#page=1)
and [AIM Problem 3](https://aimath.org/WWN/convexgeometry/convexgeometry.pdf#page=1)
at the [2007 workshop](https://aimath.org/pastworkshops/convexgeometrysch.pdf#page=1).
Vu treats smooth bodies, [Bárány and Reitzner](https://arxiv.org/abs/1010.3582)
Poisson samples in fixed polytopes. Pardon covers arbitrary planar bodies in
the [Poisson](https://arxiv.org/abs/1003.4209) and
[fixed-count](https://arxiv.org/abs/1110.5656) models.
[Thäle](https://arxiv.org/abs/2612.00369) gives a stronger planar
Kolmogorov rate than implied here. [Grygierek, Theorem 1.4 and ensuing
questions](https://arxiv.org/pdf/1904.00881#page=4) gives smooth-test
multivariate approximation for smooth positive-curvature bodies, including
*all* intrinsic volumes, and asks about covariance rank. The present
theorem concerns only ordinary volume and face counts.

**Existing internal work.** The technical companion [U: Common-cap bounds
and fixed-count transfer](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bf5420c06a19073eefddb28db46e9990d4a23128/results/discrete-geometry-and-tilings/r285-random-hull-affine-limits/LOCAL-ESTIMATES.md)
to R285 already contains a scalar normal approximation calculation, through
its (21), despite not claiming or ranking a separate CLT. It uses
[R191](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bf5420c06a19073eefddb28db46e9990d4a23128/results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md)
for the common-cap method. We do **not** count the scalar CLT as a new
discovery. Section 1 below extracts the smooth joint estimate needed here,
and the appendix gives an alternative proof of the depth gain.
Bárány and Reitzner's [§4, Claims 4.1–4.2](https://www.renyi.hu/~barany/cikkek/121.pdf#page=7) and [§6](https://www.renyi.hu/~barany/cikkek/121.pdf#page=14) already use isolated caps and hidden apex points for individual variance lower bounds. For joint weak area–vertex normality in a fixed planar polygon, see [Groeneboom, Theorem 1.1](https://arxiv.org/pdf/1109.3118#page=2), following Nagaev and Khamdamov. The new ingredients here are a refinement of the isolated-cap construction giving a common positive volume density simultaneously with *unimodular* face increments, a high-probability count of usable sites, and a joint total-variation approximation. A bounded prior-art search is not
a priority certificate.

## 1. Smooth approximation from the local-estimates companion

Constants below may depend on $d$ only. We spell out the dependence on U.
Its (2) gives $m\gtrsim(\log n)^{d-1}\to\infty$,
$w(t)\lesssim t^{2/(d+1)}$ for small $t$, and
$w(\lambda t)\lesssim\lambda^dw(t)$ for $\lambda\ge1$.
Together with the upper bounds in R191 it gives $\Sigma\preceq C m I$
by Cauchy–Schwarz. We shall use, for some $\gamma>0$,
$$
 \left|\mathbb E h((X-\mu)/\sqrt m)-
 \mathbb E h((Z-\mu)/\sqrt m)\right|
 \lesssim m^{-\gamma}\|h\|_{C^3_b}.
 \tag{2}
$$
Here the norm bounds $h$ and all derivatives through order three.

For the derivation put $L=C_0\log m$, $\tau=L/n$, $b=m^{-1/(32d)}$.
U (14)–(18) supply a vector of local sums $G=\sum_{\ell=1}^J G_\ell$
on the Poisson process, also evaluable on a fixed-size sample. Use the
same caps and the same conditioning for every coordinate. These are sums
of individual facet scores with caps of volume at most $\tau$, after
integrating out all Poisson points in $W(b/n)$ conditional on the rest.
In particular they are functions of the sample in $W(\tau)$. In the
Poisson law, writing $C$ for possibly different dimensional constants,
$$
 \|X-G\|_2\lesssim \sqrt m\,m^{-c_0},\quad
 J\lesssim m(1+\log m)^C,\quad
 D\lesssim m^{1/32}(1+\log m)^C,\quad
 \max_\ell\|G_\ell\|_4\lesssim(1+\log m)^C,
 \tag{3}
$$
where $c_0>0$ and $D$ is the maximum closed neighborhood size of a
dependency graph. Different coordinate functions for the same cap use
the same local Poisson restriction. No positive lower bound for the
covariance of a general linear combination is needed.

For clarity, let $T=\sum_\ell Y_\ell=(G-\mathbb E G)/\sqrt m$ in the Poisson
law, $M=\operatorname{Cov}T$, $u=\max_\ell\|Y_\ell\|_4$. For a standard
smooth test and $Z_M\sim N(0,M)$ the Ornstein–Uhlenbeck solution
$$
 g(x)=-\int_0^\infty
 \left[\mathbb E h(e^{-s}x+\sqrt{1-e^{-2s}}Z_M)-\mathbb E h(Z_M)\right]ds
$$
has derivatives of orders one through three bounded by the corresponding
bounds for $h$ divided by the order. Differentiating in $s$ and using
Gaussian integration by parts gives
$M:\nabla^2g-x\cdot\nabla g=h-\mathbb E h(Z_M)$, also for singular $M$.
For a closed neighborhood $N_\ell$ write $T_\ell=\sum_{j\in N_\ell}Y_j$.
Independence gives $\mathbb E\,Y_\ell\cdot\nabla g(T-T_\ell)=0$.
Taylor expansion about $T$ gives
$$
 \mathbb E[T\cdot\nabla g(T)]
 =\mathbb E\sum_\ell\sum_{j\in N_\ell}
 Y_\ell^\top\nabla^2g(T)Y_j+O(JD^2u^3\|h\|_{C^3_b}).
$$
In a summand remove all variables in $N_\ell\cup N_j$ from $T$ to
make the Hessian independent of the two factors. Restore them after
factoring expectations. Each removal and restoration costs at most
$C D u^3\|h\|_{C^3_b}$ by Hölder and the derivative bound. The resulting
sum is $M:\mathbb E\nabla^2g(T)$. Consequently the smooth error is at most
$C J D^2 u^3\|h\|_{C^3_b}\lesssim m^{-1/4}\|h\|_{C^3_b}$.
Also $\mathbb E|T|^4\lesssim1$ by U (19)–(20) coordinatewise.
The covariance matrices for $X/\sqrt m$ and $G/\sqrt m$ differ by
$O(m^{-c_0})$ in the Poisson law by (3). Gaussian expectations with two
covariances differ by at most $C\|\Delta M\|\|\nabla^2 h\|_\infty$:
interpolate the covariance linearly, differentiate and integrate by parts,
adding $\epsilon I$ and passing to the limit if necessary. This proves
(2) in that law, by Lipschitz continuity and (3).

For the fixed-size model, the likelihood ratio on $W(\tau)$ is bounded by
$1+C(p+1/n)$ and its difference from one in Poisson $L^2$ is
$O(\sqrt{p+1/n})$, where $p=w(\tau)\lesssim m^{-1/(d+1)}$. This follows
by evaluating the ratio
$\Pr(\operatorname{Pois}(n(1-p))=n-q)/\Pr(\operatorname{Pois}(n)=n)$ at
a Poisson mode as in U (21), with $q$ the number of retained points.
It transfers expectations of $h(T)$ and all first and second moments of $T$
with error $O(\sqrt{p+1/n})$ times the corresponding norm, by the fourth
moment bound. For the $L^2$ error in (3), first replace $X$ by U's
truncated score $F_0$ coordinatewise with error $O(m^{-2})$ in **each**
model by U (15); only $F_0-G$ is then transferred by the bounded likelihood
ratio. Thus recentering and replacing the covariance as above gives (2)
with a possibly smaller $\gamma$. The Poisson centering of $T$ was kept
fixed during the likelihood-ratio comparison.

## 2. Many potential sites

Use a saturated system from the [economic cap covering, Theorem 3.2](https://www.renyi.hu/~barany/cikkek/121.pdf#page=5)
at $t=1/n$. It has $\asymp m$ centers $x_i$ with $v(x_i)=t$ and disjoint
half Macbeath regions
$D_i=x_i+\tfrac12(M_i-x_i)$, $M_i=K\cap(2x_i-K)$.
Here $|D_i|\asymp t$ by U (4). Let $\ell_i\ge0$ be affine with minimum
zero and $\ell_i(x_i)=1$ such that $\{\ell_i\le1\}\cap K$ is a minimum
cap at $x_i$. Set $A_i=\{\ell_i\le 2\}\cap K$. Then
$D_i\subset A_i$, $|A_i|\le2^d t$. Whenever $D_j$ meets $A_i$ one has
$\ell_i(x_j)\le4$ by symmetry of $M_j$, so $D_j\subset\{\ell_i\le6\}$.
At most $C$ of the disjoint $D_j$ can meet $A_i$, by dilation of caps.
The directed graph so obtained has bounded outdegree, and hence every
induced undirected subgraph has bounded average degree. Greedy selection
therefore retains $\asymp m$ sites with
$$
 D_j\cap A_i=\varnothing\qquad (i\ne j).
 \tag{4}
$$
The $A_i$ themselves need not be disjoint. However
$$
 \int_K \left(\sum_i\mathbf1_{A_i}\right)^2\lesssim m/n.
 \tag{5}
$$
Indeed the disjoint $D_i$ have volume $\gtrsim1/n$, and when $x\in A_i$
all of $D_i$ shares this cap with $x$. Hence the multiplicity is at most
$C n V_{2^d/n}(x)$, where $V_u(x)$ is the volume of all points sharing
a cap of volume $\le u$ with $x$. Use R191 (6) and wet-part growth.

In each site use affine coordinates taking $x_i$ to zero and normalizing
$D_i$ between the unit ball and the ball of radius $d$. Original volume
equals $J_i$ times coordinate volume with $nJ_i\asymp1$. Write the new
coordinates as $(u,z)\in\mathbb R^{d-1}\times\mathbb R$ with
$\ell_i=1-\lambda z$. The parameter $\lambda$ is bounded above and
below by positive constants: the unit ball gives the upper bound; $A_i$
contains the unit ball and has bounded coordinate volume, so coning
from a central disk bounds its radius, and it contains a point with
$\ell_i=0$. For any $y\in K\setminus A_i$ we have
$$
 z(y)\le-c,\qquad |y|\le C |z(y)|.
 \tag{6}
$$
Indeed the segment from zero to $y$ reaches the plane $\ell_i=2$ inside
the bounded cap $A_i$.

Fix a small regular $(d-1)$-simplex $W$ around zero in the plane $z=0$,
strictly inside the unit ball. Choose $d$ disjoint small open balls
around its vertices, called the wall boxes. Choose a small open region
$B$ above the wall, of positive volume and with closure strictly in
$\{|u|<\rho,\ 0<z<\rho\}$ inside the unit ball; the precise choice is
made below. For one point in each wall box let $W'$ be their simplex.
The boxes can be taken so small that every $p\in B$ lies above $W'$,
and every segment $[p,y]$, $y\in K\setminus A_i$, crosses the relative
interior of $W'$. To verify this first take $W'=W$. The intersection
has horizontal norm at most $(1+C)\rho$ by (6), strictly less than half
the inradius for small $\rho$. For perturbations, the wall plane has
equation $z=l(u)$ with arbitrarily small affine coefficients; (6) ensures
$z(y)-l(u(y))\le-c'|z(y)|$, while $0<z(p)-l(u(p))\le2\rho$.
The same bound with an enlarged constant gives the claim, since the
projected wall still contains a fixed disk.

A site is active if the sample inside $A_i$ consists of exactly one point
per wall box and $r+1$ points in $B$. Reveal the sample outside all $B$'s
and the counts inside them, so that by (4) activity is known. Condition
also on the locations in inactive $B$'s. The remaining locations are
independent uniform samples in their respective $B$'s, in **both** models.

Let $H$ denote the number of active sites. Each site has probability
bounded below by a positive constant because all prescribed regions have
volume comparable to $1/n$ and $|A_i|\lesssim1/n$. Under the Poisson
law the absolute covariance of two activity indicators is at most
$C n|A_i\cap A_j|$: replace the shared process for one indicator by an
independent copy, which changes the outcome only if at least one copy is
nonempty. Thus $\mathbb EH\gtrsim m$ and $\operatorname{Var}H\lesssim m$
by (5). The event depends only on $W(2^d/n)$, so the bounded likelihood
ratio of Section 1 transfers its lower-tail probability to the fixed-count
model. In both models
$$
 \Pr\{H<c m\}\lesssim m^{-1}.
 \tag{7}
$$

## 3. An independent mixed increment on each active site

On $H\ge 2$, delete the hidden points of the active sites. At every such
site the remaining hull has the wall simplex $W'$ as a facet: all other
points are outside $A_i$ on the inward side of its plane, and there is at
least one other wall. Reinsert each site's points in any order. If $Q$
is the hull of $W'$ and its hidden points, the new hull is the union
of the old hull and $Q$, with intersection exactly $W'$.
Indeed each segment joining an exterior sample point to a hidden point
crosses the interior of the wall; taking convex combinations preserves
the crossing property. More explicitly, for two convex combinations on
opposite sides, distribute the intersection weights among individual
crossings proportionally to the products of their barycentric weights
times the sum of the two endpoint distances to the plane. Wall vertices
can be included separately. This proves convexity of the union.
In general position the two simplicial boundaries are glued along the
wall with the wall facet deleted; proper subfaces of the wall remain.
For example, mixing an exterior and a hidden vertex in a supporting
facet would put a relative interior point of the wall on the boundary,
impossible because the union is full dimensional on both sides there.
The change in $X$ is therefore
$$
 \left(-nJ_i |Q|_{\rm coord},
       ( f_j(Q)-\tbinom d{j+1})_{0\le j<r}\right).
 \tag{8}
$$
Indeed $r-1\le d-2$. Conditional on the revealed data, these increments
are independent and the rest is fixed.

We construct $B$ so that (8) dominates a fixed fraction of a product law:
the first coordinate is uniform on an interval of fixed length $\ell>0$
(translation may depend on the site and wall); independently the integer
part is uniform on
$$
 a_k=\left(\binom{d+1+k}{j+1}-\binom d{j+1}\right)_{0\le j<r},
 \qquad 0\le k\le r.
 \tag{9}
$$
All constants are uniform in the allowed wall perturbations.

For the unperturbed wall take, for each $k$, the cyclic $d$-polytope
with $d+1+k$ vertices, a hull of distinct points on the moment curve.
Every subset of at most $r$ vertices is a face: the polynomial with
double roots at their parameters is nonnegative of degree at most $d$
and gives the exposing affine form. The polytope is simplicial and in
general position by Vandermonde. Affinely place a chosen facet on $W$
with the other vertices above. The projective transformation
$$
 (u,z)\longmapsto (u/(1+Tz),\,z/(1+Tz))
$$
fixes the wall and, for large $T$, puts all other vertices arbitrarily
near the origin with positive height. It preserves the face lattice,
since it and its inverse preserve segments on the respective domains.
By scaling heights down further we may arrange a common positive
coordinate volume $v_*$ for the finitely many patches. For $k<r$ put
$r-k$ additional points strictly inside the patch near a top vertex,
so there are always $r+1$ hidden points. The open region $B$ can be a
small cylinder containing all these hidden configurations, with compact
closure in the region specified in Section 2. Shrink the wall boxes
after choosing $B$.

These configurations are stable under small perturbations: strict
facet orientations persist, as does strict interiority of the fillers.
In open neighborhoods with these types, volume depends smoothly on the
vertices by triangulation. Its derivative in some hidden height is
nonzero at each prototype, since scaling all hidden heights scales the
volume, with $W$ fixed. Restrict this one coordinate initially to a tiny
interval where its derivative has fixed sign and magnitude bounded above
and below. By shrinking open boxes of the other coordinates and wall
perturbations, its image always covers a common interval about $v_*$.
The change of variables in this one coordinate and the positive uniform
density in the other boxes give a uniform lower bound for the volume
density on that interval, for each $k$. Scaling by $-nJ_i$, with
$nJ_i\asymp1$, leaves a common site-specific interval of length at least
$\ell$ and a common positive density lower bound. This proves the
minorization.

The columns $a_k-a_{k-1}$, $1\le k\le r$, have entries
$\binom{d+k}{j}$, $0\le j<r$. Their determinant is one: the
Vandermonde on consecutive nodes divided by $\prod_{j=0}^{r-1}j!$.
Thus the differences form a basis of $\mathbb Z^r$, not just of
$\mathbb R^r$. The product law just obtained has covariance uniformly
bounded below by $c I$. A mixture containing it with mass bounded below
has the same property by total variance. Conditional independence and
(7) now prove the lower covariance bound of (1).

## 4. Smoothing and total variation

By the minorization, each active increment can be sampled by an independent
Bernoulli choice with a common probability $p_0>0$ of using the product
law, and the residual distribution otherwise. With probability
$1-O(1/m)$, at least $c' m$ increments use the product law, by (7) and
the binomial lower tail. Given these choices and all residual terms, the
sum of the selected increments is a translate of a sum of independent
copies of the same product law (use a common interval length).

For $s$ such copies, translating the sum by $(h,k)\in\mathbb R\times
\mathbb Z^r$ changes its total variation by at most
$C(|h|+\|k\|)/\sqrt s$. For the continuous part, the density of the sum
of $s$ centered uniforms of length $\ell$ is even and unimodal by successive
convolution, and its maximum is $O(1/\sqrt s)$. The latter follows for
$s\ge2$ by Fourier inversion and
$\int_{\mathbb R}|\sin u/u|^sdu\lesssim s^{-1/2}$ (Gaussian comparison
near zero, a strict bound below one on compact sets away from zero, and
a power tail). Its translation cost is at most the maximum times $|h|$.
For a count shift by $a_j-a_{j-1}$, reveal all outcomes except the choices
between these two neighboring types. The number left is
$\operatorname{Bin}(s,2/(r+1))$; conditionally the count of one type is
a fair binomial. Translation by one costs at most the maximum point mass
by unimodality, hence $O(1/\sqrt s)$ after averaging, by the binomial tail
bound and Stirling. This argument includes $r=1$ when the number left is
always $s$. Use the fixed unimodular basis and the triangle inequality
for all integer shifts.

Let $U$ be independent uniform on $\{0\}\times[-1/2,1/2]^r$. After adding
$U$, a fractional translation by $\theta\in[0,1]$ in a count coordinate
costs exactly $\theta$ times the cost of translation by one, by integrating
the piecewise constant density on the unit cells. Thus for
$Y=(X+U-\mu)/\sqrt m$ and arbitrary $v\in\mathbb R^{r+1}$,
$$
 d_{\rm TV}(\mathcal L(Y),\mathcal L(Y+v))
 \lesssim m^{-1}+\|v\|.
 \tag{10}
$$
Here the bad conditioning event is charged only its probability.
For $Y_0=(Z-\mu)/\sqrt m$ the same bound without $m^{-1}$ holds by
the covariance lower bound and Gaussian translation.

Convolve both laws with a fixed smooth compactly supported probability
density at scale $\epsilon\in(0,1)$. By (10) the two smoothing errors total
$O(\epsilon+m^{-1})$ in total variation. The convolution of any indicator
with that reflected density has $C_b^3$ norm $O(\epsilon^{-3})$.
Thus (2) and $\|U\|\lesssim1$ bound the distance between the smoothed laws
by $C\epsilon^{-3}(m^{-\gamma}+m^{-1/2})$. Taking
$\epsilon=m^{-\min(\gamma,1/2)/4}$ proves polynomial decay in total
variation between $Y$ and $Y_0$. Undo the scaling and centering, then
apply $R$, noting $R(X+U)=X$ almost surely. This proves (1).

## Verification notes

* Sections 2–3 do not presume disjoint expanded caps. Independence is
  needed only for hidden boxes after conditioning. Equation (5) controls
  the count of active sites, not the probability of complete disjointness.
* The uniform common density in Section 3 and the determinant-one condition
  are both necessary. Positive covariance alone does not imply total
  variation normality of rounded counts.
* The smooth comparison uses U's fourth moment only for the projected
  sum $G$, never for the original hull. Dependence on the rest of U is
  explicitly isolated in Section 1. The delicate depth improvement it uses
  has the following independent proof.

## Appendix: an alternative self-improvement lemma

For $z\in\mathrm{int}(K)$ put $M_z=K\cap(2z-K)$, and $D=K-z$.
We record
$$
 |M_z|\asymp v(z),\qquad |D^\circ|\gtrsim 1/v(z).
 \tag{A1}
$$
Indeed $|M_z|\le 2v(z)$ by symmetry. Take $d$ vectors in $D^\circ$ maximizing
absolute determinant $b$, with dual basis $u_1,\ldots,u_d$. The coefficients
of every vector of $D^\circ$ in the maximizing basis are bounded by one in
absolute value by determinant replacement. Thus $\pm u_i\in D$, so
$|M_z|\ge2^d/(d!b)$. In coordinates $\sum a_i u_i$ the body $D$ satisfies
$a_i\le1$, so the cap $\sum a_i\ge0$ has volume at most $d^d/b$. Also
$|D^\circ|\ge b/d!$, proving (A1).

We repeatedly use two observations. For a nonnegative affine function $\ell$
on $K$ with minimum zero, dilation about a minimizer gives
$|\{\ell\le \lambda r\}|\le\lambda^d|\{\ell\le r\}|$ for $\lambda\ge1$.
Consequently, if $u=\alpha z+(1-\alpha)z'$ with $z,z'\in K$, then
$v(u)\ge\alpha^d v(z)$: apply the dilation estimate to a minimizing cap at
$u$. The function $v$ is continuous, since it is the minimum over directions
of continuous cap volumes cut through the point.

### A midpoint kernel with a depth gain

Set $q(x,y)=v((x+y)/2)$ and $k(x,y)=1/q(x,y)$, ignoring null boundary sets.
First the operator with kernel $k$ is bounded on $L^2(K)$ uniformly in $K$.
For clarity, put $h(\xi)=\sup_{x\in K}\langle x,\xi\rangle$ and
$$
 Lf(\xi)=\int_K e^{\langle x,\xi\rangle-h(\xi)}f(x)\,dx.
$$
Then $\|L\|_{2\to2}\le(2\pi)^{d/2}$. Indeed, for compactly supported
$g\in L^2(\mathbb R^d)$ insert the complex multiplier $\zeta$ in the exponent
of the pairing $\langle Lf,g\rangle$, giving $H(\zeta)$. This is entire and
bounded on $\Re\zeta\ge0$ by $\|f\|_1\|g\|_1$; Plancherel gives
$|H(iu)|\le (2\pi)^{d/2}|u|^{-d/2}\|f\|_2\|g\|_2$ for real $u\ne0$.
Apply the maximum principle on growing right half-disks to
$\zeta^{d/2}(1+\epsilon\zeta)^{-d}H(\zeta)$, using the branch positive on
positive reals. The outer-arc bound tends to zero for fixed $\epsilon>0$.
Evaluate at $1$ and send $\epsilon\downarrow0$. By integration of sublevel
volumes, the kernel of $L^*L$ at $x,y$ is
$d!2^{-d}|(K-(x+y)/2)^\circ|\gtrsim k(x,y)$ by (A1). Tonelli and positivity
give the asserted operator bound.

**Depth improvement.** For some $0<a<1$ depending only on $d$, the kernel
$$
 k_a(x,y)=k(x,y)\big(q(x,y)/v(x)\big)^a
 \tag{A2}
$$
also gives a uniformly bounded $L^2(K)$ operator.

Here are details of the self-improvement. Fix $x,y$ in the interior and
$r=q(x,y)/v(x)$. Choose a dimension-only $B>1$ large enough as below. For
each integer $j\ge0$ with $B^j\le r$, choose on the segment from $x$ to
$(x+y)/2$ a point $z_j$ of depth $B^j v(x)$. Write
$U_j=z_j+\tfrac12(M_{z_j}-z_j)$. Each $u\in U_j$ satisfies
$$
 v(u)\asymp v(z_j),\quad q(x,u)\lesssim v(z_j),\quad
 q(u,y)\asymp q(x,y).
 \tag{A3}
$$
To see this, $u=\tfrac12 z_j+\tfrac12 b$ with $b\in K$, while any
nonnegative affine function on $K$ satisfies $\ell(u)\le(3/2)\ell(z_j)$
by symmetry of $M_{z_j}$. Also $\ell(x)\le2\ell(z_j)$ and
$\ell(z_j)\le2\ell((x+y)/2)$. Applying the dilation estimates of this appendix
to minimizing caps proves all upper bounds and $v(u)\ge2^{-d}v(z_j)$.
Finally $(u+y)/2$ has convex-combination coefficients at least $1/8$ on
each of $x,y$, so $q(u,y)\ge4^{-d}q(x,y)$. This proves (A3).
Choosing $B>3^d$ makes the $U_j$ disjoint by the depth bounds, and
$|U_j|\gtrsim v(z_j)$ by (A1).

For $M\ge1$ let $T_M$ have kernel $k(x,y)\min(r^a,M)$, and write $T$ for
the operator of kernel $k$. Initially $\|T_M\|\le M\|T\|$. For $r\ge1$,
integrating the product kernel of $T T_M$ over the disjoint $U_j$ shows
$$
 (T T_M)(x,y)\gtrsim k(x,y)\min(r^a,M)
 \sum_{0\le j\le\lfloor\log_B r\rfloor} B^{-aj}.
$$
Indeed $q(u,y)/v(u)\gtrsim r/B^j$, and all implicit constants can be chosen
uniformly for $0<a<1$. If $r^a\ge2$ the sum is at least
$1/[2(1-B^{-a})]\gtrsim 1/a$. Otherwise $T_M(x,y)\le2k(x,y)$.
Thus by positivity
$\|T_M\|\le2\|T\|+C_d a\|T\|\|T_M\|$.
Choose $a$ small enough to absorb the last term, then use monotone
convergence. This proves (A2).

Let $V_t(x)$ be the volume of the set of $y$ sharing with $x$ a cap of
volume at most $t$. Such pairs satisfy $q(x,y)\le t$ and belong to
$W(t)^2$. Consequently, for $0<s\le t$,
$$
 \|\mathbf1_{W(s)} V_t\|_2\lesssim t (s/t)^a\sqrt{w(t)},\qquad
 \int_{W(s)} V_t(x)\,dx\lesssim t(s/t)^a w(t).
 \tag{A4}
$$
Indeed, on the pairs in question with $x\in W(s)$,
$t(s/t)^a k_a(x,y)=(t/q)^{1-a}(s/v(x))^a\ge1$. Apply (A2) to
$\mathbf1_{W(t)}$, then Cauchy–Schwarz. Measurability here and for common
caps of finite tuples follows by minimizing over directions, taking the
least halfspace of each direction containing the tuple.

For further background, [Ziegler, Theorem 3.3](https://arxiv.org/pdf/1709.02021#page=6) identifies the affine lattice of simplicial face vectors, and [§5, Proposition 5.4](https://arxiv.org/pdf/1709.02021#page=11) uses projective simplex-facet gluing. The abstract lattice and gluing operation are prior. The contribution here is the uniform simultaneous minorization of the continuous and lattice variables and the resulting total-variation bound. See the [smooth covariance companion](GRYGIEREK.md) for a separate theorem about all intrinsic volumes in the smooth Poisson model.
