# The ellipsoid minimum for every sufficiently high order, uniformly over all bodies

Research draft. Proposed proof, pending independent review. This argument uses [the leading-coefficient inequality](PROOF.md) and explicitly depends on the external projection-volume theorems listed there.

## 1. Result and strategy

Use the notation of [the companion](PROOF.md); in particular
$$
 \delta_m(K)=\frac{|D_mK|}{|K|^m},\qquad
 P(K)=\frac{|\Pi K|}{|K|^{n-1}},\qquad B=B_2^n.
$$
Thus $D_m K$ is the set of relative translations for which $m+1$ copies of $K$ have common intersection, and $\Pi$ is the ordinary projection body.

**Theorem.** For each fixed $n\ge3$ there is an $m_0(n)$ such that for all $m\ge m_0(n)$ and every convex body $K$ in $\mathbb R^n$,
$$
 \delta_m(K)-\delta_m(B)\ \ge\ 2^{-n-1} m^n\big(P(K)-P(B)\big)\ \ge\ 0.
 \tag{1}
$$
In particular ellipsoids are the only minimizers. No bound on $m_0(n)$ is claimed. The companion already gives the minimum for $n=3$ and every $m\ge2$. For $n\ge4$ this does not settle all the small orders.

**Inputs.** This theorem is conditional on Petty's projection-volume inequality with ellipsoid rigidity in the given dimension. Specifically, these inputs are [Chen–Feng–Li–Xi–Xu, Theorem 1.1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/741/12780-pettyinequality.pdf) in dimension three and [*Petty's projection-volume conjecture in dimensions at least four*, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Pettys-projection-volume-conjecture-in-dimensions-at-least-four-September-24-2026/paper.pdf) for $n\ge4$. We use the stated results of those 2026 preprints, not a new proof of the global projection-volume problem. The local estimates in §§2–6 below do not require those preprints. Compare [Saroglou–Zvavitch, Theorem 1.3](https://arxiv.org/pdf/1511.03381#page=3), which obtains a strict local Petty comparison with a surface-area density hypothesis. We need a quantitative estimate for arbitrary Hausdorff perturbations, including polytopes. [Haddad–Langharst–Livshyts–Putterman](https://arxiv.org/pdf/2503.06191) treat the polar difference body and give lower estimates for the primal problem; here the claimed sharp inequality is for the primal volume.

The companion gives
$$
 \delta_m(K)=\sum_{j=1}^n \binom{m+1}{j}c_j(K),\qquad
 c_n(K)-c_n(B)\ge n!2^{-n}\big(P(K)-P(B)\big).
 \tag{2}
$$
To turn this into a **uniform** result, we prove
$$
 |c_j(K)-c_j(B)|\le C_n(P(K)-P(B)),\qquad 1\le j<n.
 \tag{3}
$$
One cannot just invoke compactness as $K$ approaches an ellipsoid. We establish quadratic estimates there with no smoothness or curvature assumptions. Two points matter: smoothing of the first variation of projection support in the correct norm, and the cost of nearly degenerate configurations of active points in the smallest enclosing ball.

## 2. Normalization and a spherical estimate

All spherical integrals use probability measure $\sigma$ on $S^{n-1}$. Write $\bar f=\int f\,d\sigma$ and $\nabla$ for the spherical gradient. Normalize affinely to centroid zero, scalar covariance and mean radial function one. Put
$$
 \rho_K=1+g,\qquad \bar g=0,\qquad
 \epsilon=\|g\|_{H^1}=\bigg(\int(g^2+|\nabla g|^2)\,d\sigma\bigg)^{1/2}.
$$
This normalized class is compact. Indeed first put bodies between $B$ and $nB$ by John's theorem. Centering, whitening by inverse square root of covariance and rescaling the radial mean are continuous operations on this compact family. The resulting normalization is unique up to orthogonal transformations since affine maps between centered scalar-covariance bodies are similarities. Every normalized ellipsoid is $B$.

In the local arguments let $K\to B$ in Hausdorff distance in this normalization. Then $\|g\|_\infty+\|\nabla g\|_\infty\to0$, where gradients are taken almost everywhere. In fact $\rho_K=1/h_{K^\circ}$, and the support function $h$ of a body between $(1-\delta)B$ and $(1+\delta)B$ satisfies $h^2+|\nabla h|^2\le(1+\delta)^2$ at differentiability points by the support point formula. Along unit-speed great circles $h''+h\ge0$ distributionally by convexity. Hence $h$ is uniformly semiconvex (second derivative bounded below) and $1/h$ uniformly semiconcave (second derivative bounded above); the latter follows by composition or one-dimensional smoothing and the uniform first derivative bound. In particular $g$ is uniformly semiconcave. The normalization also gives
$$
 \|\operatorname{proj}_{\{0,1,2\}}g\|_{H^1}=O_n(\epsilon^2)
 \tag{4}
$$
for the projection onto spherical harmonics of degrees $0,1,2$. Expand the centroid integrals $\int u(1+g)^{n+1}\,d\sigma=0$ and traceless second moments $\int(uu^t-I/n)(1+g)^{n+2}\,d\sigma=0$; their remainders have size $O_n(\int g^2)$.

We use the spherical Hardy–Littlewood maximal operator $M$ on geodesic balls, bounded on $L^2$. For a Lipschitz function $f$ with either uniform lower or uniform upper geodesic second derivative bound, and any $0<\eta<1$, we have for $r=\operatorname{dist}(u,v)$ sufficiently small
$$
 |f(v)-f(u)|\le \eta r^2+C_\eta r\,M(|\nabla f|)(u).
 \tag{5}
$$
Constants here can depend on dimension and the one-sided bound. To see this, change sign to get lower bound $-L$, $L\ge1$. At a differentiability point in the ball of radius $2r$ about $u$, let the gradient length be $a>\eta r$. For directions with cosine at least $1/2$ to that gradient, derivatives along the outgoing geodesics stay at least $a/4$ up to distance $\eta r/(4L)$. This sector occupies a fixed positive fraction (depending on $\eta,L,n$) of the ball of radius $3r$ about $u$. Thus $a\le C_\eta M(|\nabla f|)(u)$. The essential gradient bound $\eta r+C_\eta M(|\nabla f|)(u)$ on the $2r$ ball bounds the slope between $u,v$ by local integration (or approximate the arc by nearby arcs and use Fubini and continuity). This proves (5).

It follows in particular that
$$
 0\le \overline{h_K}-1=O_n(\epsilon^2).
 \tag{6}
$$
Indeed $h_K(u)=\max_v \rho_K(v)\langle u,v\rangle$, and maximizing $v$ have $r=o(1)$ uniformly. Thus $h_K(u)-\rho_K(u)$ is bounded by the maximum of $\eta r^2+C_\eta r M(|\nabla g|)(u)-c r^2$ with absolute $c>0$. Take $\eta<c$ and use the $L^2$ bound.

## 3. A projection-support linearization for rough perturbations

Put $q=h_{\Pi K}/\kappa_{n-1}-1$ and let $\mathcal R$ be the normalized Funk transform (average on the great sphere perpendicular to the argument). We claim
$$
 \|q-(n-1)\mathcal Rg\|_{H^1}=o(\epsilon).
 \tag{7}
$$
The little-oh is along any normalized sequence tending to $B$ with $\epsilon>0$.

Write $c=n\kappa_n/(2\kappa_{n-1})$, so $c\int|u\cdot v|\,d\sigma(v)=1$. By Cauchy's formula and the area element for the radial graph,
$$
 1+q(u)=c\int|u\cdot(v+s(v))|\,d\sigma(v),\qquad
 v+s(v)=(1+g)^{n-1}v-(1+g)^{n-2}\nabla g.
$$
These area formulas apply to Lipschitz radial graphs. We have
$$
 \|s\|_\infty=o(1),\qquad s=(n-1)g v-\nabla g+o_{L^2}(\epsilon).
$$
The linearized operator is
$$
 Ls(u)=c\int\operatorname{sgn}(u\cdot v)\,u\cdot s(v)\,d\sigma(v).
$$
Its Euclidean gradient, extending homogeneously of degree one, at the unit sphere is
$$
 c\int \left[\operatorname{sgn}(u\cdot v)s(v)+2\delta(u\cdot v)(u\cdot s(v))v\right]\,d\sigma(v).
 \tag{8}
$$
Here the delta kernel means spherical equator integration with mass $(n-1)\kappa_{n-1}/(n\kappa_n)$. Formula (8) follows distributionally by differentiating the sign, first for smooth data. The equator operator is bounded on $L^2$ by rotational invariance and Jensen; the approximations $\delta_h(t)=1_{|t|<h}/(2h)$ give strong $L^2$ convergence by uniform integral bounds and convergence on continuous functions. Thus (8) holds for $L^2$ data and $L:L^2\to H^1$ is bounded. Integration by parts on the sphere, using
$$
 \operatorname{div}\big(\operatorname{sgn}(u\cdot v)\nabla_v(u\cdot v)\big)
 =-(n-1)|u\cdot v|+2\delta(u\cdot v),
$$
gives $L((n-1)g v-\nabla g)=(n-1)\mathcal Rg$.

Here are details justifying differentiation to first order in $H^1$ even for oscillating $s$. Set
$$
 S_v(u)=\operatorname{sgn}(u\cdot(v+s(v)))-\operatorname{sgn}(u\cdot v),\qquad a_v=|s(v)|.
$$
It suffices to prove
$$
 \left\|\int\big[S_v(u)-2\delta(u\cdot v)\,u\cdot s(v)\big]v\,d\sigma(v)\right\|_{L^2_u}
 =o(\|s\|_2).
 \tag{9}
$$
Indeed the exact Euclidean gradient of the absolute-value integral uses $\operatorname{sgn}(u\cdot(v+s(v)))(v+s(v))$ almost everywhere, by Fubini and dominated differentiation. The remaining error is $c\int S_v s(v)\,d\sigma(v)$, bounded in $L^2$ by $C\|s\|_\infty\|s\|_2$ as seen below. The ambient gradient controls both function and spherical gradient by homogeneity.

For unit $v,w$ let $d(v,w)=\sqrt{1-(v\cdot w)^2}$. For small $a,b>0$ and $d=d(v,w)>0$,
$$
 \sigma\{|u\cdot v|\le a,\ |u\cdot w|\le b\}\le C_n ab/d .
 \tag{10}
$$
When $d\le 4\max(a,b)$ use the smaller single-strip bound. Otherwise the constrained orthogonal projection of $u$ onto the two-plane has norm bounded away from one, and its density there is bounded since $n\ge3$. Changing to coordinates $(x,y)=(u\cdot v,u\cdot w)$ costs $1/d$. Since $|S_v|\le2\,1_{\{|u\cdot v|\le a_v\}}$, squaring the remaining error and using (10) proves the claimed bound by the Schur test: the kernel $1/d$ has uniformly bounded row integrals.

For (9), replace $\delta$ by $\delta_h$ and square. Each of the four product kernels after integration in $u$ is bounded by $C a_v a_w/d$, by (10). For $d<\xi$ their total contribution is bounded by $C_n \xi^{n-2}\|s\|_2^2$, since the row integral of $1/d$ there is $O_n(\xi^{n-2})$. Fix $\xi>0$. On $d\ge\xi$ the combined kernel after taking $h\downarrow0$ has absolute value bounded by
$$
 C_{n,\xi} a_v a_w (a_v+a_w).
 \tag{11}
$$
We spell out the cancellation. In $(x,y)$ coordinates near zero write $u=u(x,y,\omega)$ with $\omega$ a unit direction in the orthogonal complement of the two-plane (two choices if $n=3$). Both this map and the density in $dx\,dy\,d\sigma(\omega)$ have bounded first derivatives there, uniformly for $d\ge\xi$. For a pair with $a_v a_w>0$ let $h\le\min(a_v,a_w)$. In the four products the region of integration is inside $|x|\le a_v,\ |y|\le a_w$. Freeze the smooth density and the $u$ multiplying $s(v),s(w)$ at $u_0=u(0,0,\omega)$. The density and the linear factors of the delta terms then incur integrated errors at most the right side of (11). For the sign terms replacing $\operatorname{sgn}(x+u\cdot s(v))$ by $\operatorname{sgn}(x+u_0\cdot s(v))$ can change it only in an $x$ interval of length at most $C_\xi a_v(a_v+a_w)$ about $-u_0\cdot s(v)$, independent of $y$; multiply by the $O(a_w)$ integrated bound in $y$ for the other factor. Similarly for the other sign. With everything frozen the double integral factors and vanishes, since the signed step in $x$ integrates to $2u_0\cdot s(v)$, precisely the integral of the frozen delta term. This proves the limsup bound (11); zero-length shifts are trivial. The bound $C a_v a_w/d$ allows passage in the integrated estimate even if the $a_v$ are not bounded below. Sending first $\|s\|_\infty$ to zero and then $\xi$ to zero proves (9), hence (7).

## 4. Local coercivity of the projection-volume deficit

Along every sequence under consideration $q/\epsilon$ is precompact in $H^1$. Indeed the Funk transform is compact on $H^1$ in $n\ge3$: by Funk–Hecke the multipliers are zero on odd degrees and on degree $2j$ are
$$
 (-1)^j\prod_{i=1}^j\frac{2i-1}{n+2i-3}.
$$
These are the ratios at zero and one of the corresponding Gegenbauer polynomials, and tend to zero. Use (7) and boundedness of $g/\epsilon$.

We need the following sharp one-sided conversion for $H=(\Pi K)/\kappa_{n-1}$:
$$
 \int (h_H-\rho_H)\,d\sigma\le \tfrac12\int|\nabla q|^2\,d\sigma+o(\epsilon^2).
 \tag{12}
$$
Pass to a subsequence with $q/\epsilon\to f$ strongly in $H^1$. For each $u$, take $v$ attaining $\rho_H(u)=h_H(v)/(u\cdot v)$ with $u\cdot v>0$. Then $r=\operatorname{dist}(u,v)=o(1)$ uniformly since $H\to B$, and
$$
 h_H(u)-\rho_H(u)=q(u)-q(v)-\rho_H(u)(1-u\cdot v).
$$
Choose any fixed smooth $f_0$ and apply (5) to $q-\epsilon f_0$. Its one-sided bound is uniform, independent of $f_0$ for sufficiently small $\epsilon$ with $f_0$ fixed. Taylor expansion of $f_0$ gives
$$
 0\le h_H(u)-\rho_H(u)
 \le r\left(\epsilon|\nabla f_0(u)|+C_\eta M(|\nabla(q-\epsilon f_0)|)(u)\right)
 -(1/2-\eta-o(1))r^2 .
$$
Maximize in $r$, integrate and divide by $\epsilon^2$. The limsup is at most
$$
 \frac{(\|\nabla f_0\|_2+C'_\eta\|f-f_0\|_{H^1})^2}{2-4\eta}.
$$
Approximate $f$ by smooth $f_0$ and let $\eta\downarrow0$. This proves (12), since the argument applies along every strongly convergent subsequence.

Averaging the projection-support formula over $u$ gives
$$
 \bar q=\int|v+s(v)|\,d\sigma(v)-1
 =\tfrac12\int\big((n-1)(n-2)g^2+|\nabla g|^2\big)\,d\sigma+o(\epsilon^2).
$$
The radial volume formula yields
$$
 |K|/\kappa_n=1+\tfrac12 n(n-1)\int g^2\,d\sigma+o(\epsilon^2).
$$
For $H$ use $\rho_H^n\ge h_H^n-n h_H^{n-1}(h_H-\rho_H)$, (12), $\|q\|_\infty=o(1)$ and $\|q\|_2=O(\epsilon)$. Thus
$$
 |H|/\kappa_n\ge 1+n\bar q+\tfrac12 n\int((n-1)q^2-|\nabla q|^2)\,d\sigma+o(\epsilon^2).
$$
Putting $Q(f)=\int(|\nabla f|^2-(n-1)f^2)\,d\sigma$ gives
$$
 \frac{P(K)}{P(B)}-1\ge \frac n2 \big(Q(g)-Q(q)\big)+o(\epsilon^2).
$$
By (4), (7) and the multipliers above, this is at least $c_n'\epsilon^2$ for all sufficiently close normalized bodies. Indeed on degrees at least three, $Q$ controls $H^1$ squared by the spherical eigenvalues $k(k+n-2)$, while the absolute multipliers of $(n-1)\mathcal R$ there are at most $3/(n+1)<1$. We have proved
$$
 P(K)-P(B)\ge c_n''\epsilon^2
 \tag{13}
$$
locally, with no assumed boundary regularity.

## 5. Cone measure of the reference difference body

Fix a positive integer $\ell$; constants in §§5–6 can depend on $n,\ell$. Put $N=n\ell$ and $A=D_\ell B$. We will use the probability measure on $\partial A$ obtained by pushing uniform measure in $A$ radially to its boundary. We derive a chart for this measure.

A point in $A$ is a tuple of relative positions of $\ell+1$ points fitting in a unit ball; we may use relative differences $y_j-y_0$, since the reference ball is centrally symmetric. On $\partial A$ the smallest enclosing ball has radius one. Center its point configuration at the origin. The minimizing center is unique by strict decrease of all squared distances at a midpoint if there were two distinct centers. It belongs to the convex hull of the points at maximal distance, since otherwise moving it toward a separating direction decreases the maximal distance. Choose a minimal subset $I$ of those points with zero in its convex hull. Its $k$ points are affinely independent, $2\le k\le\min(n+1,\ell+1)$, and span a $d=k-1$ dimensional linear space $E$. Denote them by $u_1,\ldots,u_k$ in label order. They lie on the unit sphere in $E$ with zero in the relative interior of their simplex. Write $p_j\in B$ for the remaining points. Conversely these data give a smallest ball of radius one by the positive convex combination condition.

Up to a constant depending only on $n,\ell,k$ the cone measure on this chart is
$$
 \Delta^{\,n-d+1}\,dE\,\prod_{i=1}^k d\sigma_E(u_i)\prod_{j\notin I}dp_j,
 \qquad \Delta=\big|\det((1,u_i^t)_{i=1}^k)\big|,
 \tag{14}
$$
restricted to the indicated active conditions, with orthonormal coordinates on $E$, invariant Grassmann measure $dE$ and uniform spherical measure in $E$ (two atoms if $d=1$). In particular the remaining points are independent uniform points of $B$. Here and below the finite set $I$ indexes labels, while $1,\ldots,k$ index its ordered active vectors.

For verification, insert a radial variable $s\in(0,1)$ multiplying the whole configuration, and insert an arbitrary center $z\in\mathbb R^n$ by mapping the points to $z+s u_i$ and $z+s p_j$. The change from all point coordinates to the first point and differences has absolute determinant one; differentiation in $z$ gives identity on the first point and zero on the differences. Thus the augmented Jacobian computes the desired radial one. Each inactive variable contributes $s^n$; after eliminating these blocks consider the active points alone. Infinitesimal motion of $E$ is a map $L:E\to E^\perp$, contributing $sL u_i$ in the perpendicular coordinates (use a graph chart orthonormalized at its origin). In the $E$ coordinates, the tangential derivatives of the unit vectors give $s^{k(d-1)}$; in the remaining radial rows the variables $(ds,dz_E)$ contribute determinant $\Delta$. For each perpendicular direction the variables from $dz_{E^\perp}$ and the corresponding row of $L$ give $s^d\Delta$. The product is $s^{N-1}\Delta^{n-d+1}$ up to constant normalizations, giving (14) after radial integration. This is a change of variables off a null set: extra points on the reference sphere besides the chosen $I$ are images of parameter sets with one fewer dimension under smooth local charts, and with the other points strictly inside the displayed data are unique. The same calculation applies for $d=1$ with no spherical tangent variables.

We need the inverse-square estimate
$$
 \mathbb E(\Delta^{-2}\mid I)<\infty
 \tag{15}
$$
for every chart of positive mass. It is immediate from (14) if $d<n$. If $d=n$, we have to integrate $1/\Delta$. The minors of the $k\times d$ matrix of rows $u_i^t$, signed as cofactors of the first column, all have the same sign by the positive convex combination; thus $\Delta$ dominates the magnitude of every such minor. Take the product of Gram–Schmidt distances of $u_1,\ldots,u_{d-1}$ from their preceding spans and multiply it by the larger of the distances of the last two points from the span of those $d-1$. This is the larger of two minors in absolute value. For integrability of its inverse drop the active restrictions, using independent sphere points. Until step $d-1$ the conditional probability of a distance at most $t$ is $O_n(t^2)$ for $0<t<1/2$, by codimension at least two. At the last step the maximum of two independent codimension-one distances obeys the same estimate. These bounds follow directly by spherical coordinates around the subspace. All the inverse first moments are therefore conditionally bounded, proving (15) by iteration.

## 6. Fixed-order variation at the ball

We will show
$$
 |\delta_\ell(K)-\delta_\ell(B)|\le C_{n,\ell}\epsilon^2 .
 \tag{16}
$$
For the upper bound, $K\mapsto D_\ell K$ is Minkowski linear: it is the linear image of the Cartesian power $K^{\ell+1}$ by differences. Average over rotations of $K$ and use Brunn–Minkowski in dimension $N$, approximating the rotation average by finite sums. The average body of the rotations of $K$ is $\overline{h_K} B$, and all $\ell$th difference bodies of these rotations have the same volume. Thus
$$
 |D_\ell K|\le (\overline{h_K})^N |A|
 \le (1+C\epsilon^2)|A|
$$
by (6). The denominator $|K|^\ell$ differs from $|B|^\ell$ by $O(\epsilon^2)$.

For the lower bound, let $Y$ have the cone measure of §5. Write $r_K(Y)=\max\{r:rY\in D_\ell K\}$. Since $D_\ell K$ uses differences of the form $p_0-p_j$, use that same sign in the charts (negate the relative differences in §5; the Jacobian and cone law are unchanged). It suffices to prove
$$
 \mathbb E r_K(Y)\ge 1-C\epsilon^2 ,
 \tag{17}
$$
because $|D_\ell K|/|A|=\mathbb E r_K(Y)^N$ by radial integration.

On each chart solve the system in $t\in\mathbb R$, $z\in E$,
$$
 t+u_i\cdot z=g(u_i),\qquad 1\le i\le k .
$$
Thus $t$ is the barycentric average of $g(u_i)$ with the weights representing zero, and
$$
 |t|\le\|g\|_\infty,\qquad |z|\le C\Delta^{-1}\sum_i|g(u_i)|.
$$
Rotation invariance, (15) and $\bar g=0$ give, conditionally on each label chart,
$$
 \mathbb E t=0,\qquad \mathbb E(t^2+|z|^2)\le C\epsilon^2 .
 \tag{18}
$$
Indeed one can average first over a common rotation, leaving the weights and determinant fixed. With $G=M(|\nabla g|)$, likewise $\mathbb E\sum_i G(u_i)^2\le C\epsilon^2$. We have $\|G\|_\infty=o(1)$.

We verify the radial gain $1+t$ up to an integrable quadratic loss. For sufficiently small fixed $|z|$ and any trial scale $s\in[3/4,5/4]$, the direction of $su_i+z$ differs from $u_i$ by spherical distance $O(|z|)$. By (5) and Taylor's inequality for length,
$$
 \begin{aligned}
 \rho_K(\widehat{su_i+z})&\ge 1+g(u_i)-C(|z|^2+G(u_i)^2),\\
 |su_i+z|&\le s+u_i\cdot z+C|z|^2 ,
 \end{aligned}
$$
where the hat denotes unit direction. Hence all active points lie in $K$ whenever
$$
 1+t-s\ge C_0\big(|z|^2+\textstyle\sum_i G(u_i)^2\big)
$$
for large fixed $C_0$.

Inactive points with $|p_j|<1/2$ lie in $K$ after this scaling and shift for $|z|$ small. For the rest set $b_j=\widehat p_j$, $a_j=|p_j|$ and
$$
 H_j=C_1\big(|t|+|z|+|g(b_j)|+G(b_j)^2\big).
$$
For $s\le1+t$ the same angular estimate from (5) gives
$$
 |sp_j+z|-\rho_K(\widehat{sp_j+z})
 \le -(1-a_j) + H_j -\tfrac12(1+t-s)
$$
with a sufficiently large $C_1$. Choose
$$
 s=1+t-C_0\big(|z|^2+\textstyle\sum_i G(u_i)^2\big)
       -2\sum_{j:\ a_j\ge1/2} H_j\,1_{\{1-a_j\le H_j\}},
 \tag{19}
$$
where the last sum uses only inactive indices. For $|z|$ below a sufficiently small fixed threshold and $K$ sufficiently close to $B$, this is in $[3/4,5/4]$. All points now belong to $K$, so $r_K(Y)\ge s$ since $z$ is a common shift. If $|z|$ exceeds the fixed threshold, the trivial $r_K(Y)\ge0$ gives $r_K(Y)\ge 1+t-C|z|^2$ after enlarging the constant.

The loss in (19) has expectation $O(\epsilon^2)$. For the last terms condition on the active data and the directions of the remaining points. Their radii have density $n a^{n-1}$ on $[0,1]$, so each term costs at most $C\mathbb E H_j^2$. This is $O(\epsilon^2)$ by (18), independence of uniform directions, and $\int G^4\le\|G\|_\infty^2\int G^2=O(\epsilon^2)$. This proves (17), hence (16).

## 7. Conclusion

By triangular inversion in (2), (16) for finitely many fixed orders gives $|c_j(K)-c_j(B)|\le C_n\epsilon^2$ for $j<n$. Equation (13) therefore proves (3) in a neighborhood of the ball. On the rest of the normalized compact class use continuity and the stated global Petty inequality with its ellipsoid equality characterization; $P(K)-P(B)$ has strictly positive minimum there. This proves (3) globally by affine invariance.

Finally, (2)–(3) bound the difference on the left of (1) below by
$$
 \left[2^{-n}n!\binom{m+1}{n}
  -C_n\sum_{j<n}\binom{m+1}{j}\right]\big(P(K)-P(B)\big).
$$
The bracket is $2^{-n}m^n+O_n(m^{n-1})$. This proves (1), with the threshold independent of $K$.
