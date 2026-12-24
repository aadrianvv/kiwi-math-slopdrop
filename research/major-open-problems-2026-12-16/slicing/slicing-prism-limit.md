# Prism limits of symmetric local maximizers: the middle-third obstruction

Research note, 16 December 2026. No sharp universal bound claimed.

Let $F(K)=\det\operatorname{Cov}(\mathrm{unif}\ K)/|K|^2$. In dimension $n=d+1\ge2$, let $K_j$ be centrally symmetric local maximizers of $F$ among centrally symmetric convex bodies, centered at zero and normalized to covariance $I$. Suppose in Hausdorff distance
\[
 K_j\longrightarrow Q\times[-\sqrt3,\sqrt3].
\]
Write $P_j$ for the horizontal projection, $a_j(y)=\max\{t:(y,t)\in K_j\}$ and $L_j=|K_j|/(2|P_j|)$.

**Claim.** If along this sequence $K_j$ are not vertical Cartesian products, then
\[
 \limsup_{j\to\infty}\inf_{y\in P_j} a_j(y)/L_j\ \le -1/3.
\]
Equivalently, along any such sequence there is a vertical fiber lying entirely below $-(1/3-o(1))\sqrt3$, and by symmetry one entirely above $(1/3-o(1))\sqrt3$. This applies in any choice of aligned orthogonal coordinates, including after rotations tending to the identity. In particular a neighborhood of any indicated prism contains no nonproduct local maximizer whose vertical chords all meet the middle plane (e.g. a body with the corresponding reflection symmetry). Exact vertical products in this normalization have interval height $2\sqrt3$; their bases are again symmetric local maximizers in one lower dimension by multiplicativity of $F$. Rotated or skew-aligned products must not be mistaken for a contradiction to the fiber condition in a different direction.

This uses a one-segment test and a strict convex-test covariance consequence of nonsmooth first variation. Kipp’s gauge dimension bound and special local classifications are different assertions: see https://doi.org/10.1007/s00454-026-00829-7 and https://arxiv.org/pdf/2407.01353. No priority claim.

## 1. Inherited strict convex-test covariance

For any centered isotropic symmetric local maximizer $K\subset\mathbb R^n$, any continuous nonnegative $w$ on the unit sphere, any continuous convex function $g$ on $\mathbb R^n$,
\[
 \int_{\partial K}(|x|^2-n-2)w(\nu(x))g(x)\,dS(x)\ \ge 0. \tag{1}
\]
Here $\nu$ is the unique outer normal at surface-a.e. point. Indeed intersect the conditions
\[
 u\cdot x+t[w(u)g(x)+w(-u)g(-x)]\le h_K(u),\qquad |u|=1,
\]
for $t\ge0$. The intersection is symmetric convex; it suffices first to use a maximum of finitely many affine functions, and passes to general $g$ by uniform approximation on compacta by supporting affine maxima. For affine maxima the intersection lies between $(1\pm Ct)K$ for small $t$, and at a ray endpoint $x$ with unique normal $\nu$ the relative radial derivative is
$-[w(\nu)g(x)+w(-\nu)g(-x)]/(x\cdot\nu)$.
This follows by minimizing the radial ratios over normals and the finite pairs of affine branches: maximizing sequences of active denominators have normals tending to the unique active normal at $t=0$. Polar integration and dominated convergence then give the derivative of $\log F=\log\det(\int_K xx^\top)-(n+2)\log |K|$ as $-2/|K|$ times the integral in (1). Testing $g=\pm1$ yields equality for constants.

The inequality passes to the Hausdorff limit of normalized bodies even if the neighborhoods of maximality shrink. Indeed the radial functions converge uniformly and radial endpoint normals converge a.e.: at a common regular direction every normal subsequential limit supports the limiting endpoint and is therefore the unique limiting normal. The Jacobian $dS=\rho^n d\sigma/(x\cdot\nu)$ is bounded by the uniform radius bounds. The limit $Q$ is centered, symmetric and isotropic. Use $w(\nu)=h_Q(\nu_{\rm hor})$, $g=g(y)$ on the product limit in (1). The top and bottom disappear; on the sides integrate $z^2-1$ over the interval. For cone probability $d\pi=(x\cdot\nu_Q)dS/(d|Q|)$ on $\partial Q$ we obtain
\[
 E_\pi[(|X|^2-d-2)g(X)]\ge0. \tag{2}
\]

In fact for any convex $g$ on $\operatorname{int} Q$ integrable on $Q$, and $Y$ uniform in $Q$,
\[
 E[(|Y|^2-d)g(Y)]\ge0,\quad\text{with equality only for affine }g. \tag{3}
\]
Apply (2) to $x\mapsto g(tx)$ for $0<t<1$, valid by approximation with supporting planes on a compact subset of the interior. For $T$ with density $dt^{d-1}$ (i.e. $d\cdot t^{d-1}$ with respect to Lebesgue $dt$ on $(0,1)$), independent of $X\sim\pi$, $TX$ is uniform in $Q$. Hence the left side of (3) is at least
\[
 E[((d+2)T^2-d) H(T)],\qquad H(t)=E_\pi g(tX).
\]
This is nonnegative by Chebyshev covariance, since $H$ is even convex and thus nondecreasing on $(0,1)$ while $E[(d+2)T^2-d]=0$. Equality implies $H$ is constant by strict monotonicity of $t^2$ and continuity. Subtract a supporting affine function at $0$ from $g$. The remainder is nonnegative with mean zero at every $t$, hence zero on the interior (or integrate over $T$ and use continuity). This proves (3).

## 2. The one-segment condition in endpoint variables

Suppress $j$. Let $Y$ be uniform on $P$, and write
\[
 C=E YY^\top,\quad b=E Ya(Y),\quad s=E a(Y)^2,\quad L=Ea(Y)=|K|/(2|P|).
\]
No sign assumption on $a$ is made. The bottom is $-a(-y)$; integration of $xx^\top$ along the fibers and isotropy give
\[
 E[a YY^\top]=L I_d,\qquad E[Ya^2]=0,\qquad E[a^3]=3L.
\]
The convex bodies $K+t[-e_n,e_n]$, $t\ge0$, have volume ratio $1+t/L$ and unnormalized second moment divided by $|K|$
\[
 I+(t/L)A+(t^2+t^3/(3L)) e_n e_n^\top,\qquad
 A=\begin{pmatrix} C&b\\b^\top&s\end{pmatrix}.
\]
By (1) with $w(\nu)=|\nu_n|$ and $g=\pm1$ the first derivative vanishes, i.e. $\operatorname{tr} A=n+2$. Indeed the top and bottom are integrated over $P$ by the projection Jacobian, and the remaining vertical boundary has zero weight. Thus the logarithmic second derivative is $2+(n+2-\operatorname{tr}(A^2))/L^2\le0$. Expanding and using $\operatorname{tr}(C-I)=3-s$ gives exactly
\[
 \|C-I\|_F^2+2|b|^2+(3-s)^2\ \ge 2 E[a(a-L)^2]/L. \tag{4}
\]
With $D=E(a-L)^2$ the moment identities also give
\[
 b=-E[Y(a-L)^2]/(2L),\qquad
 3-s=D+E[a(a-L)^2]/L. \tag{5}
\]

## 3. Escape of every normalized perturbation to the boundary

Restore $j$. Then $P_j\to Q$, $L_j\to\sqrt3$, all endpoint heights are uniformly bounded, and $a_j\to\sqrt3$ uniformly on $(1-\varepsilon)P_j$ for any fixed $\varepsilon>0$, by convex-body convergence and positive inradii. Thus $D_j\to0$. If $D_j=0$, equality a.e. of chord endpoints gives the claimed exact product by closure. Suppose otherwise and put
$u_j(y)=(a_j(y)-L_j)/\sqrt{D_j}$ on $P_j$. These functions are concave. Extended by zero to a fixed large ball they are uniformly bounded in $L^2$ and have a weakly convergent subsequence; call the weak limit $u$, supported on $Q$. Its restriction to $\operatorname{int}Q$ has a concave representative. For instance, on any fixed compact interior set the bounds on local averages bound $u_j$ from below by Jensen on uniformly small balls. A large positive value would force comparable values on a ball of fixed size by concavity and that lower bound on a slightly larger set, contrary to the $L^2$ bound. Interior oscillation bounds give local Lipschitz bounds by one-dimensional concavity; take a locally uniform subsequence.

By (5), $b_j=O(D_j)$ and $3-s_j=O(D_j)$. The three normalized moments of $u_j$ against $1,Y,|Y|^2$ therefore tend to zero: the last one is $L_j(d-\operatorname{tr} C_j)/\sqrt{D_j}$ by isotropy. Thus (3) with $g=-u$ shows $u$ affine, and orthogonality to $1,Y$ gives $u=0$. It follows in particular from the horizontal moment identity that
\[
 (I-C_j)/\sqrt{D_j}=E[YY^\top u_j]/L_j\longrightarrow0, \tag{6}
\]
along every such subsequence and hence on the sequence. The entire left side of (4) is now $o(D_j)$.

## 4. Why the threshold is $-1/3$

Put $\eta_j=(L_j-a_j)/L_j$, convex on $P_j$. It tends uniformly to zero on each fixed fractional contraction $(1-\varepsilon)P_j$. It is uniformly bounded. We claim, for $B_j=\max(0,\sup_{P_j}\eta_j)$,
\[
 \limsup_j\left(\frac{E\eta_j^3}{E\eta_j^2}-\frac34 B_j\right)\le0. \tag{7}
\]
Fix $\delta>0$ small. Along any ray from the origin parameterized by relative radius $t\in[0,1]$, the region $\eta_j>\delta$, if nonempty, lies in $1-o(1)<t\le1$ uniformly in the ray and is a final interval. On this interval $z=\eta_j(t)$ is strictly increasing by convexity, and the inverse $t(z)$ is increasing concave; its a.e. derivative is nonincreasing. The endpoint value is understood as the interior limit for integration. With $b\le B_j$ the terminal value on this ray, the quotient of the integrals of $z^3$ and $z^2$ against $dt$ is at most
\[
 \frac{\int_\delta^b z^3 dz}{\int_\delta^b z^2 dz}
 =\frac34\left(b+\frac{\delta^3}{b^2+b\delta+\delta^2}\right)
 \le\frac34 B_j+\frac\delta4.
\]
This follows by Chebyshev against $z^2dz$ with decreasing inverse derivative (the inverse is Lipschitz for fixed $\delta$ and large $j$ by the lower bound on forward secant slopes). The radial factor $t^{d-1}$ costs only $1+o(1)$ uniformly. Where $\eta_j\le\delta$, use $\eta_j^3\le\delta\eta_j^2$ pointwise. Combining the rays and then letting $\delta\downarrow0$ proves (7).

Finally (4) and (6) give $E[a_j(a_j-L_j)^2]/(L_jD_j)\le o(1)$, so $E\eta_j^3/E\eta_j^2\ge1-o(1)$. By (7), $\liminf B_j\ge4/3$, exactly the asserted obstruction. This does not exclude arbitrary sequences with fibers near only one end of the limiting interval, nor does it prove all maximizers are products.

## 5. All prism exceptions removed in dimension three

This part uses [the cube isolation theorem, §4](slicing-cross-products.md), only for the last sentence. The planar factor statement itself is independent of it.

**Planar factor conclusion.** In any dimension, if a normalized Hausdorff limit $K$ of symmetric local maxima splits as an orthogonal Cartesian product $Q\times W$ with $\dim Q=2$, then $Q$ is a square. Thus in dimension three, *any* prism limit forces the nearby local maximizers to be parallelepipeds, up to linear equivalence. Equivalently, no sequence of non-parallelepiped symmetric local maximizers in dimension three can approach any prism. Skew products normalize to orthogonal products because the covariances of the independent factors add in complementary subspaces and whitening takes these subspaces to orthogonal ones: concatenate separately whitened factor matrices and observe that the resulting square matrix times its transpose is the identity.

First, $Q$ inherits the affine equalities in (1) for arbitrary continuous normal weights, not just the cone covariance in (2). Indeed use weights $|\nu_Q|w(\nu_Q/|\nu_Q|)$ extended as zero for zero horizontal component, and affine tests of the horizontal point, on the product limit. The vertical-block squared norm integrates to its dimension. Each factor is isotropic.

Here is the classification of any such symmetric planar body. Let $q(y)=|y|^2-4$. On a maximal edge with unit tangent $v$, midpoint $c$ and half-length $l>0$, the normal atom gives zero affine moments of $q$. From $\int_{-l}^l t q(c+tv)\,dt=0$ obtain $c\cdot v=0$, so $c=h\nu$ with $h>0$, and $h^2+l^2/3=4$. At either endpoint $q=2l^2/3>0$. Off the edge interiors $q=0$ for arclength-a.e. point: disintegrate arclength by the outer normal (defined a.e.). The countably many edge normals contribute only their edges up to endpoints, and every other supporting line exposes a singleton, on which the conditional zero mean forces $q=0$.

If there are no edges the boundary is the circle of radius two by continuity. Otherwise, at an edge endpoint there is a small open boundary arc where $q\ge c_0>0$. Every edge meeting this arc has $2l^2/3\ge c_0$, since the maximum of $q$ on an edge is its endpoint value. There are only finitely many such edges by finite perimeter, and their union covers the arc by the preceding a.e. assertion and closedness. Thus another edge abuts that endpoint, necessarily of the same length. Propagation in both directions closes a polygon, because the common lengths are positive and the perimeter finite. It is regular: all apothems and edge lengths agree, all vertices are on the same centered circle, and each edge subtends the same angle in $(0,\pi)$ since the origin is interior. Symmetry makes the number of edges even.

Second, every fixed unit direction inherits the exact second-order segment inequality at the limit. The quantities $q_e=2|\pi_{e^\perp}K|/|K|$ and
\[
 A_e=\frac{\int_{\partial K}|\nu\cdot e|xx^\top dS}{2|\pi_{e^\perp}K|}
\]
are continuous under this convergence by the same radial change of variables as in §1. Thus §2 gives
\[
 q_e^2(2+\|A_e-I\|_F^2)\ge2. \tag{8}
\]
For a unit $e$ in the planar factor, both $q_e$ and the test value are exactly the planar quantities: the other block of $A_e$ is the identity and the mixed entries vanish by independence and symmetry.

For a regular even $N$-gon, $N\ge6$, take $e$ **parallel to any one of its edges**. Write $\theta=\pi/N$, $u=\tan^2\theta\le1/3$. Its apothem $h$ and half-edge length $l$ satisfy $l=h\tan\theta$, $h^2=12/(3+u)$, and area is $Nhl$. The projected interval has length $2h$, hence $q_e=4/(Nl)$ and $A_e$ has diagonal entries $C=h^2/3=4/(3+u)$ and $4-C$ (trace four); off-diagonal entries vanish by reflection. Consequently the left side of (8) is
\[
 \frac{8}{3\pi^2}\left(\frac{\arctan\sqrt u}{\sqrt u}\right)^2
 \frac{6u^2+20u+22}{3+u}\le\frac{176}{9\pi^2}<2.
\]
Indeed $\arctan\sqrt u/\sqrt u\le1-u/3+u^2/5$ by integrating $1/(1+t^2)\le 1-t^2+t^4$. The difference
\[
 (22/3)(3+u)-(1-u/3+u^2/5)^2(6u^2+20u+22)
 =2u-\frac{176}{45}u^2-\frac{148}{45}u^3-\frac{32}{25}u^4-\frac6{25}u^6
\]
is nonnegative since the quotient by $u$ decreases to a positive value at $1/3$. The disk has exactly the limiting value $176/(9\pi^2)$ by continuity (or $q_e=2/\pi$, $C=4/3$). Both cases contradict (8), so only the square remains.

In dimension three $W$ is an interval, so the normalized limiting product is a cube. By [the cross-product rigidity theorem, §§1–4](slicing-cross-products.md) with one-dimensional factors, every sufficiently close body satisfying the Wulff inequalities is a linear image of that cube. This is an isolation statement **modulo affine equivalence**, not literal isolation within the orbit, and does not classify bodies having no prism limit.

### Consequence in dimension three: an inradius gap for local maxima

There is $\delta>0$ such that every isotropic origin-symmetric local maximizer in dimension three other than a parallelepiped has $\min h_K\ge\sqrt3+\delta$. Indeed the area density of any one-dimensional marginal on $[-h,h]$ is even, nonincreasing on $[0,h]$, and has concave square root on the interior by Brunn–Minkowski. Comparing with the uniform density and the density proportional to $(h-|t|)^2$ gives $h^2/10\le1\le h^2/3$: the latter comparison is strict unless the density is uniform, and on $[0,h]$ the ratio to $(h-t)^2$ is nondecreasing by concavity of the square root. Thus the normalized class is compact (outer radius $\le\sqrt{10}$ and inner radius $\ge\sqrt3$; covariance passes to Hausdorff limits). If the claimed gap failed, a subsequence of normalized non-parallelepiped local maxima would converge to an isotropic body with some support $h=\sqrt3$. Its parallel slices normal to that direction have equal area throughout the open interval of heights. By inclusion of interpolated slices, Brunn–Minkowski and its equality characterization, any two interior slices are translates. The translation depends affinely on the height, since inclusion of translates with equal area is equality, and the endpoint slices follow by closure. The mixed covariance entries vanish, so the translation slope is zero. This is exactly a prism limit, contradicting §5. The gap is existential and does not yield the conjectured sharp bound.
