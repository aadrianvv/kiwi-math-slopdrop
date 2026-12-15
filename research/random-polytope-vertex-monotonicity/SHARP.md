# Sharp extremal orders for the gain of one more point

Let $\Delta_n(K)=\mathbb Ef_0(P_{n+1})-\mathbb Ef_0(P_n)$ for the hulls of independent uniform points of a convex body $K\subset\mathbb R^d$ with nonempty interior.

**Theorem.** For each $d\ge2$ and all sufficiently large $n$,
$$
\inf_K\Delta_n(K)\asymp_d \frac{(\log n)^{d-2}}{n},
\qquad
\sup_K\Delta_n(K)\asymp_d n^{-2/(d+1)}.
\tag{1}
$$
A fixed simplex and a fixed Euclidean ball realize the respective orders. The body in each extremum can depend on $n$. This is an order statement, not a determination of exact extremizers or leading constants. It concerns the vertex count only.

This companion uses the lift and cap formulas of [the monotonicity proof](PROOF.md), abbreviated M, extending [Aiger's three-dimensional method](https://arxiv.org/pdf/2612.05819). The point here is the **uniform sharp lower order** in (1), rather than positivity or the orders at particular fixed bodies. The upper extreme is also obtained from the usual wet-part bound and a ball calculation. For the lower extreme, we relate the gain to support-plane gaps on caps, sum their contributions over local boundary charts, and estimate them from below via the silhouettes in dimension $d-1$. We use the classical [Bárány–Larman wet-part bounds, as in Bárány, Theorem 6.3](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=6). We give the example estimates directly.

## 1. Radial defects and supporting planes

All constants in the sequel depend only on $d$. Normalize affinely to $|K|=1$, centroid 0 and $c B^d\subset K\subset C B^d$ for positive dimensional constants (John normalization followed by centering; the centroid is uniformly interior, e.g. by compactness). Let $w>0$ be sufficiently small. We use the cap-centroid body $B_w$ of M §1. For $z\in\partial K$ write $p=(1-\delta)z$ for the corresponding boundary point of $B_w$, and $C_z=K\cap\{u\cdot y\ge t\}$ for the cap with centroid $p$ and volume $w$, $|u|=1$. Put
$$
x=1-\delta,\qquad \tau=1-\frac{t}{u\cdot z},\qquad
\eta=\tau-\delta,\qquad
R(z,w)=1-x^d-d x^{d-1}\eta.
$$
Write $d\lambda_K$ for the cone probability measure on $\partial K$, the pushforward of uniform volume by radial projection $\pi(y)=y/\|y\|_K$, where $\|\cdot\|_K$ is the gauge of $K$. Its surface density is $(z\cdot\nu_z)/d$ for the outer unit normal $\nu_z$, bounded above and below. By M (4),
$$
\mathcal D(w):=1-Q(w)=\int R(z,w)\,d\lambda_K(z).
\tag{2}
$$

For an interior point $p$ let $M_K(p)=\{v:p\pm v\in K\}$ denote its symmetric Macbeath region **as displacements**, abbreviated $M_p$. We have
$$
d^{-1}M_p\subset C_z-p\subset d M_p,\qquad
|M_p|\asymp w,\qquad c w\le \delta\le C w^{1/d}.
\tag{3}
$$
Indeed a convex body relative to its centroid lies in $-d$ times itself (in each direction its centroid is at least $1/(d+1)$ of the width from the supporting plane, by integrating homothetic copies from the opposite extreme). This gives the second inclusion. For the first, each $v\in M_p$ has $|u\cdot v|\le d(u\cdot p-t)$ by applying the same centroid bound to the cap on the higher side. The volume comparison follows. For any supporting functional $\phi_z$ with $\phi_z(z)=1$ we have $|\phi_z(v)|\le\delta$ on $M_p$, and $M_p\supset c\delta B^d$ by convexity. These imply the last bounds.

Define
$$
J(z,w)=\frac1w\int_{C_z}(1-\phi_z(\pi(y)))\,dy\ge0.
$$
On $C_z$ one has $0\le 1-\phi_z(y)\le(d+1)\delta$ by the cap centroid bound. In particular $t>0$ for small $w$; the point $(1-\tau)z$ in the cap gives $\tau\le(d+1)\delta$. Thus $0\le J\lesssim\delta$. We claim
$$
R=dJ+O(\delta^2)\quad(d\ge2),\qquad
R\asymp J+\delta^2\quad(d\ge3).
\tag{4}
$$
For the first formula write $y=s b$ with $b=\pi(y)$, and take means for uniform $y\in C_z$. Conditionally on $b$, $s$ has density proportional to $s^{d-1}$ on $[a,1]$ with $a=t/(u\cdot b)$. We have $a\ge1-(d+1)\delta$ on the relevant rays. Thus the conditional means of $1-s$ and $s-a$ differ by $O(\delta^2)$, by comparison with uniform density on this interval. Now
$$
\delta=\mathbb E(1-s)+J+O(\delta^2),\qquad
\eta=\mathbb E\left[\frac{1-\tau}{a}(s-a)\right]
=\mathbb E(1-s)+O(\delta^2).
$$
Expanding $R$ gives the first formula.

For $d\ge3$, M (8) and the identity just before M (10) give
$$
\frac1\delta-\frac1\eta<\frac{1-w}{x}
\left[d-1-\frac{d(d-1)}{d+2}(1-w)^{1/d}\right]
=\frac{2(d-1)}{d+2}+o(1).
$$
The proof in M §§3–4 applies unchanged at $d=3$ (also [Aiger, Lemma 6.2](https://arxiv.org/pdf/2612.05819#page=15)); the closing argument of M §5 is not needed here. Hence $\eta\le\delta+(2(d-1)/(d+2)+o(1))\delta^2$, uniformly by (3). Since $2(d-1)/(d+2)<(d-1)/2$, expanding $R$ gives $R\gtrsim\delta^2$. Together with the first formula this proves (4).

For every $d\ge2$, the shell of points $s z$, $1-\delta(z,w)\le s\le1$, lies in the wet part of cap volume $w$, since each such segment lies in $C_z$. By the cited wet-part upper bound,
$$
\int \delta\,d\lambda_K\lesssim w^{2/(d+1)},\qquad
|\mathcal D(w)|\lesssim w^{2/(d+1)}.
\tag{5}
$$
For $d=2$ the integrated error in (4) is therefore $O(w^{1/2+2/3})=o(w)$ by (3). Consequently for the sharp lower bound in all dimensions it suffices to show
$$
\int J(z,w)\,d\lambda_K(z)\gtrsim w(\log(1/w))^{d-2}.
\tag{6}
$$
For this lower bound we may work throughout with smooth bodies with positive curvature, with constants independent of the smoothness: we will pass to arbitrary bodies at the level of $\Delta_n$.

## 2. Boundary charts adapted to the cap size

Fix $z,p,\delta$ as above. Set $H=\ker\phi_z$, $m=d-1$, and let $E=B B^m\subset H$ be a centered John ellipsoid of $M_p\cap H$, $B$ a positive definite linear map in $H$. Decompose vectors as $r+a z$, $r\in H$. Both coordinate projections are uniformly bounded. We have, up to dimensional dilations,
$$
M_p\asymp E+[-\delta,\delta]z,\qquad
w\asymp\delta |E|,\qquad
E\supset c\delta B^m.
\tag{7}
$$
Indeed $\pm\delta z\in M_p$, and for $r+a z\in M_p$ we have $|a|\le\delta$ and $r/2\in M_p\cap H$. These facts and (3) give (7).

Write the upper boundary along $z$ over $E$ as
$$
y(r)=r+(1-h(r))z,\qquad r\in E.
$$
The convex function $h$ satisfies $h(0)=0$ and $0\le h\le\delta$, since $p+E\subset K$. On $\tfrac12 E$ it is smooth and $|Dh(r)v|\lesssim\delta$ for $v\in E$ by convexity. In particular its gradient is uniformly bounded by (7). The cone measure in these coordinates is comparable to $dr$, and $\phi_{y(r)}(z)\asymp1$: the tangent functional taking value 1 on $z$ and zero on $v-(Dh(r)v)z$ has bounded norm and value $1-h(r)+Dh(r)r\asymp1$ on $y(r)$.

Choose a small fixed $b>0$. Uniformly on $bE$, if $p_r=(1-\delta_r)y(r)$ is the actual cap centroid on this ray, then
$$
\delta_r\asymp\delta,\qquad M_{p_r}\asymp M_p,\qquad p_r-p\in C M_p.
\tag{8}
$$
To verify this, first $(1-\delta)y(r)-p\in 2b M_p$ by convexity of $h$ and $h(r)\le b\delta$. Whenever $p'-p\in t M_p$ with $t<1$, convexity gives $(1-t)M_p\subset M_{p'}\subset (1+t)M_p$ (for the upper inclusion combine $p'\pm v$ with $p-(p'-p)/t$). Thus the region at the unadjusted depth $\delta$ is comparable to $M_p$. For any boundary point $y$, write $M(s)=M_K((1-s)y)$ for this paragraph. If $0<s\le s'\le1/4$, convexity toward 0 and toward $y$ gives
$$
\frac{1-s'}{1-s} M(s)\subset M(s')\subset\frac{s'}s M(s).
$$
Moreover $|M(s')|\gtrsim(s'/s)|M(s)|$: use the first inclusion on the central tangent section and (7) at both depths, whose geometric comparison applies to any such depth, not just a cap centroid. Since both relevant regions have volume comparable to $w$, this proves comparability of depths and regions. The last assertion in (8) follows from the coordinate expression for $p_r$ and (7).

For $r,r_0\in bE$ the cap at $y(r_0)$ contains all $s y(r)$ with
$$
|s-(1-\delta_{r_0})|\le b\delta.
$$
Indeed their differences from $p_{r_0}$ lie in $C b M_p$ by (7), using $h\le b\delta$. By (8) and (3) these points are in the cap on decreasing $b$ once; all constants in (8) can be taken independent of small $b$. Since
$$
1-\phi_{y(r_0)}(y(r))
=\phi_{y(r_0)}(z)\,[h(r)-h(r_0)-Dh(r_0)(r-r_0)],
$$
radial integration over these segments gives
$$
J(y(r_0),w)\gtrsim\frac1{|E|}
\int_{bE} [h(r)-h(r_0)-Dh(r_0)(r-r_0)]\,dr .
$$
For any fixed $r_0$, integrating the Hessian of the bracket against a smooth cutoff supported in $bE$, nonnegative and equal to 1 on $bE/2$, shows that the last integral dominates
$\int_{bE/2}\operatorname{tr}(B D^2h(r) B)\,dr$
up to a dimensional factor. Indeed in variables $r=B\xi$ integrate the Laplacian twice onto the fixed cutoff; use convexity and nonnegativity of the bracket. Integrating now over $r_0\in bE$ yields
$$
\int_{y(bE)} J\,d\lambda_K
\gtrsim \int_{bE/2}\operatorname{tr}(B D^2 h B)\,dr.
\tag{9}
$$

We may choose finitely many such charts so that the inner patches $y(bE/2)$ cover $\partial K$ and the $y(bE)$ have bounded overlap. In detail, take a maximal family with $p+\xi M_p$ pairwise disjoint for fixed sufficiently small $\xi\ll b$. Such a family is finite by (3). For a missed center $p'$ the two small regions intersect, so their underlying regions are comparable by the common intersection point and the translation comparison used in (8). Thus $p'-p\in C\xi M_p$. Its boundary ray meets the graph at a coordinate in $(b/2)E$ by projecting along $z$ and dividing by $1-\delta'\ge1/2$. It is the upper graph because the coordinate on $z$ is positive and the projected coordinate in $H$ is in the interior ball about 0 (choose $\xi$ small). Conversely all the disjoint small regions whose larger patches contain the same boundary point lie in one bounded dilation of the region about that point's cap centroid by (8). Volume comparison proves bounded overlap.

## 3. From the charts to silhouettes

For a unit vector $v$ let $P_v$ be orthogonal projection onto $v^\perp$, and let $Q_v=P_vK$ (not the scalar $Q(w)$ in (2)). For $a\in\partial Q_v$ let $H_a$ denote the tangent vector space in $v^\perp$. Fix
$$
\varepsilon=L w^{1/d}
$$
with $L$ sufficiently large and dimensional, and put
$$
A_v(a)=\operatorname{vol}_{d-2}
\left(M_{Q_v}((1-\varepsilon)a)\cap H_a\right).
$$
In dimension two use counting measure on the two endpoints of $Q_v$, with $A_v=1$. Smoothness and positive curvature ensure each $a$ has exactly one lift in $K$, a point of $\partial K$ at which $v$ is tangent. Indeed a supporting normal in $v^\perp$ exposes a singleton in $K$, and conversely such a tangent vector makes the projected point a boundary point.

We prove the comparison
$$
\int_{S^{d-1}}\int_{\partial Q_v}\frac{dS(a)}{A_v(a)}\,d\sigma(v)
\ \lesssim\ \frac1w\int_{\partial K} J\,d\lambda_K ,
\tag{10}
$$
where $dS$ and $d\sigma$ denote ordinary surface measures. It suffices to work on one chart of §2, restricting the inner integral to lifts $y(r)$ with $r\in bE/2$. Write the projection direction as
$$
v=\frac{\theta+\alpha z}{|\theta+\alpha z|},
\qquad \theta\in S(H),\quad \alpha\in\mathbb R.
$$
The exceptional directions $\pm z/|z|$ are not tangent here. Tangency is exactly $\alpha=-Dh(r)\theta$. In particular $|\alpha|\lesssim1$ and the spherical element is bounded by $C\,d\alpha\,d\sigma_H(\theta)$, by the bounded parametrization derivatives and $|\theta+\alpha z|\gtrsim1$.

Let $T r'=r'-(Dh(r)r')z$ be the tangent lifting map at $y(r)$ and set $l_\theta=1/|B^{-1}\theta|$, the central radius of $E$ along $\theta$. At the point $a=P_v y(r)$ we have
$$
A_v(a)\gtrsim\frac{|E|}{l_\theta}.
\tag{11}
$$
In fact $y(r)\pm T r'$ are within $C\delta$ of $K$ for all $r'\in E/2$ by comparison with $y(r\pm r')$. Project and multiply by $1-\varepsilon$: these points then belong to $Q_v$ because $cB^m\subset Q_v$ and $\varepsilon\ge C'\delta$ with sufficiently large $C'$ by (3). Thus $(1-\varepsilon)P_v T(E/2)$ lies in the section defining $A_v(a)$. Its $(d-2)$-volume dominates a constant times the volume of the projection of $E$ in $H$ perpendicular to $\theta$: projection along $z$ onto $H$, followed by projection perpendicular to $\theta$, sends $P_v T r'$ to the latter projection of $r'$ and has bounded norm. The asserted estimate follows by slicing $E$ along $\theta$, since its chords have length at most $2l_\theta$.

For fixed $\theta,\alpha$, write $r=\xi+s\theta$, $\xi\in H\cap\theta^\perp$. The equation $\alpha=-Dh(\xi+s\theta)\theta$ has at most one solution $s$ in the inner patch for each $\xi$, because $D^2h$ is positive definite. The projected surface measure is bounded by $C\,d\xi$ on this parametrization: the derivative of $P_v y(\xi+s\theta)$ in $\xi$ has the term involving $Ds$ killed by $P_v T\theta=0$, and the other term is uniformly bounded. The implicit function theorem applies on the open patch; the same estimate on closed patches follows using the slightly larger chart. In dimension two $\xi$ ranges in the zero space. Now integrate in $\alpha$ using $|d\alpha|=D^2h(r)[\theta,\theta]\,ds$ at fixed $\theta,\xi$. By (11) the chart contribution to the left of (10) is bounded by
$$
C\int_{S(H)}\int_{bE/2}
\frac{l_\theta}{|E|}\,D^2h(r)[\theta,\theta]\,
dr\,d\sigma_H(\theta).
$$
Since $D^2h[\theta,\theta]\le l_\theta^{-2}\operatorname{tr}(BD^2h B)$ by positive semidefiniteness and $l_\theta\gtrsim\delta$ by (7), this is at most
$$
\frac{C}{\delta |E|}\int_{bE/2}\operatorname{tr}(B D^2h B)\,dr
\lesssim \frac1w\int_{y(bE)}J\,d\lambda_K
$$
by (7) and (9). Summing over the cover proves (10). The anisotropy in (11) is important: a projection along a long axis can have a much smaller footprint, but then the directional Hessian is charged at the corresponding squared length.

## 4. A wet-part lower bound one dimension down

For each $v$ we claim
$$
\int_{\partial Q_v}\frac{dS(a)}{A_v(a)}\gtrsim
(\log(1/\varepsilon))^{d-2}.
\tag{12}
$$
This holds immediately for $d=2$. For $m=d-1\ge2$, the body $Q_v$ lies between fixed concentric balls and has $m$-volume comparable to one. By the cited Bárány–Larman lower bound its wet part of absolute cap volume $\varepsilon$ has $m$-volume at least $c\varepsilon(\log(1/\varepsilon))^{m-1}$. If $(1-s)a$ lies in that wet part, then $s<1/4$ for small $\varepsilon$ by the interior ball. When $s\ge\varepsilon$, the symmetric region about this point contains, in displacements, both $\pm sa$ and the tangent section at depth $\varepsilon$ scaled by $(1-s)/(1-\varepsilon)$, by convexity toward 0. Thus its volume is at least $c s A_v(a)$, since the support distance at $a$ is bounded below. Every halfspace containing the point contains at least half of this region. It follows that $s\lesssim\varepsilon/A_v(a)$, also true for $s<\varepsilon$ since $A_v$ is bounded. Radial integration thus gives the matching upper estimate for the wet part by $C\varepsilon\int_{\partial Q_v}A_v^{-1}dS$. This proves (12).

Combining (10) and (12) gives (6) because $\log(1/\varepsilon)\asymp\log(1/w)$. Hence by (2), (4) and (5),
$$
\mathcal D(w)\gtrsim w(\log(1/w))^{d-2}
\tag{13}
$$
for smooth strictly positively curved bodies, with no dependence of the constants or the upper threshold for $w$ on the body.

## 5. The two examples

For a ball the cap has symmetry axis through $z$, and the density of the fractional depth $s$ from the supporting plane is proportional to $(2s-s^2)^{(d-1)/2}$ on $[0,\tau]$. Thus $\tau\asymp w^{2/(d+1)}$ and
$\delta/\tau\to (d+1)/(d+3)$, so $\eta/\delta\to 2/(d+1)<1$. It follows from (2) that $\mathcal D(w)\asymp w^{2/(d+1)}$.

For a fixed simplex we prove directly
$$
|\mathcal D(w)|\lesssim w(\log(1/w))^{d-2}.
\tag{14}
$$
Use a regular simplex, centered as above. Write $z_i$ for barycentric coordinates with indices $0,\ldots,d$. It suffices to work on $z_0=0$ with $z_d$ a largest coordinate, since these patches and their permutations cover almost all the boundary. Cone measure is a constant multiple of $dz_1\cdots dz_{d-1}$ here. For $p=(1-\delta)z$ the coordinates are $p_i=(1-\delta)z_i+\delta/(d+1)$. By (3),
$$
w\asymp\delta\prod_{i=1}^{d-1}(z_i+\delta).
\tag{15}
$$
Indeed $M_p$ has barycentric displacements $|v_i|\le p_i$, $\sum_i v_i=0$; the independent coordinates $i<d$ range in this box up to a fixed dilation, since $p_d$ is largest.

For $Y$ uniform on $C_z$ the integrand defining $J$ vanishes if $\pi(Y)$ is on the same facet $z_0=0$. Otherwise some coordinate $i\ge1$ of $\pi(Y)$ is zero and hence $Y_i\le C\delta$ by the radial bound used in (4). For each such $i$ the probability of $Y_i\le C\delta$ is at most $C'\delta/p_i$. Indeed this is trivial for $p_i\le2C\delta$; otherwise if this event is possible the width of the range is at least $p_i/2$ since $p_i$ is the mean. The density is at most $d$ divided by the width, by coning each section to the two extreme levels. As $1-\phi_z(\pi(Y))\lesssim\delta$, (4) and $p_d\gtrsim1$ yield
$$
|R(z,w)|\lesssim\delta^2+\delta\sum_{i=1}^{d}\frac{\delta}{p_i}
\lesssim w\sum_{i=1}^{d-1}
\frac{\delta}{(z_i+\delta)^2}
\prod_{1\le j\le d-1,\,j\ne i}\frac1{z_j+\delta}.
$$
Use $\delta\gtrsim w$ in the product alone. For fixed other independent coordinates, define $D>0$ by
$$
w=D^2\prod_{1\le j\le d-1,\,j\ne i}(z_j+D).
$$
Then (15) gives $\delta\lesssim D$ always and $\delta\asymp D$ for $z_i\le D$ by monotonicity of the products. The integral of $\delta/(z_i+\delta)^2$ in $z_i$ is bounded by a constant, using $C/D$ up to $D$ and $CD/z_i^2$ beyond. Integrate the other coordinates over $[0,1]$ to get (14).

## 6. Returning to the sample size

For clarity, the folded identity in M §2, valid also for $d=2,3$, is
$$
\Delta_n(K)=\sum_{j=2}^d 2^{j-n}\binom{n-j-1}{d-j}
+A_n\left[\frac{\mathcal D(1/2)}{n2^{n-1}}+
\int_0^{1/2}\mathcal K(w)\mathcal D(w)\,dw\right],
$$
where $A_n=(d+1)\binom n{d+1}$ and $\mathcal K(w)=w^d(1-w)^{n-d-1}+w^{n-1}-((n-d-1)/n)w^{n-2}$. Here $\mathcal D$ is uniformly bounded up to $1/2$: the support of $B_w$ is bounded below by testing the cap optimization in M §1 with $g(y)=w(1+u\cdot y/C)$ for $K\subset C B^d$, using centering and the interior ball. Apply M (4). Thus for fixed sufficiently small $w_0>0$ only the kernel $A_n w^d(1-w)^{n-d-1}$ on $(0,w_0)$ matters up to an exponentially small error, uniformly in $K$.

This kernel puts mass bounded below on $[1/n,2/n]$ and is bounded above by $C n(nw)^d e^{-nw/2}$ for large $n$. Therefore (13) gives the lower bound in (1), and (5), (14) and the ball calculation give the other bounds by the substitution $s=nw$. The lower bound first proved on smooth positively curved bodies extends to all bodies by Hausdorff approximation by such bodies. For each fixed $n$, $\Delta_n$ is continuous under this approximation since uniform sampling laws converge in total variation and the vertex counts are bounded. All estimates have dimension-only thresholds and constants, proving (1).
