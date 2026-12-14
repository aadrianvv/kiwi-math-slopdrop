# Uniqueness of the maximal inner affine-area body in every body of revolution

Research draft. Proposed proof, pending independent review.

## 1. Statement

Write $d=m+1\ge3$, $\mathbb R^d=\mathbb R^m\times\mathbb R$ with coordinates $(x,t)$, and $B_m$ for the Euclidean unit ball in the horizontal space. Use ordinary affine surface area
$$
 \Omega(P)=\int_{\partial P}\kappa_P^{1/(d+1)}\,d\mathcal H^{d-1},
$$
where $\kappa$ is generalized Gauss curvature. Put $\Omega=0$ for lower-dimensional sets. There is no condition on the center.

**Theorem 1.** In every convex body $K$ which is an invertible affine image of a body of revolution, there is a **unique** convex body $P\subseteq K$ maximizing $\Omega(P)$ among all convex bodies contained in $K$. No symmetry of competitors and no regularity of $K$ are assumed.

In coordinates in which the sections of $K$ are $R(t)B_m$, the maximizing sections are $r(t)B_m$ on a height interval $[a,b]$. On $(a,b)$ the concave profile $r$ is $C^1$, with locally absolutely continuous derivative and classical second derivative $r''<0$ almost everywhere.

**Theorem 2.** For such $K$ with $C^4$ boundary and positive principal curvatures, $K$ is the maximizer if and only if its affine mean curvature is everywhere nonnegative, with sign positive on spheres.

The first theorem addresses the rotational case of [Bárány's uniqueness conjecture as recorded by Böröczky, Conjecture 9, p. 130](https://real.mtak.hu/86263/1/barany70kotet_VEGLEGES.pdf#page=130), including dimensions $d\ge4$. The second addresses the same class of containers in [Sheng, Trudinger and Wang, final Remark (3)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=15), with hypersurfaces allowed to touch the boundary of the container. Neither result asserts the unrestricted higher-dimensional statement.[^scope] The earlier [three-dimensional matched-section argument](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/427ad6c2eb2c544fc1dd1e6f3753d80aa2b0f319/research/lattice-affine-area/UNIQUENESS-3D.md) uses a different interpolation and no container symmetry.

For symmetry reduction we use Steiner monotonicity, as in [Ye, Theorem 3.5](https://arxiv.org/pdf/1205.6145), and concavity for graphs over a common projection, as in [Hoehner and Xing, arXiv:2503.05392, Definition 3.1 and Theorem 3.5](https://arxiv.org/pdf/2503.05392). We include the needed special cases and their equality implications. Symmetrizing alone does **not** show uniqueness among nonsymmetric competitors. The rigidity argument in §§5–7 is important for that conclusion.

## 2. Graph inequality and rotation reduction

We use the standard upper semicontinuity of affine area, its covariance $\Omega(TP)=|\det T|^{m/(d+1)}\Omega(P)$ under invertible linear maps, and translation invariance. Upper semicontinuity at lower-dimensional limits follows as well from the affine isoperimetric inequality and volume continuity. Thus the maximum exists by compactness and is positive by comparison with an interior ball. We may work with the rotational $K$ in the statement. See, for example, the background on affine area in [Schneider](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf) and [Sheng–Trudinger–Wang, (1.1)–(1.3)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=2).

Set $q=1/(d+1)$. In any chosen direction $e$, over the interior of the perpendicular projection $D$ a convex body is given by chord intervals $[g(y),f(y)]$ with $g,-f$ convex. Its affine area is
$$
 \int_D\big[(\det D^2g)^q+(\det(-D^2f))^q\big]\,dy. \tag{1}
$$
Here and below Hessians in such integrals are the almost-everywhere Alexandrov Hessians. The graph formula follows by cancellation of the slope factors in $\kappa^q d\mathcal H^{d-1}$. Over the boundary of $D$, relative interiors of nontrivial chords have zero curvature wherever twice differentiable. Their endpoints, including singleton chords, have zero $(d-1)$-measure: they are measurable graphs over $\partial D$, covered by Lipschitz charts of dimension $d-2$, so this follows by Fubini in the chart times the chord direction.

For two bodies over the **same** projection, average corresponding graph functions with weights $1-s,s$ to obtain an interpolant. Its affine area is at least the weighted average of the two affine areas. Indeed $X\mapsto(\det X)^q$ is concave for positive semidefinite $m\times m$ matrices by the determinant inequality and $mq<1$. At an interior weight equality when one matrix is positive definite requires equality of the matrices: equality of the determinants follows by the strict scalar power, and strict concavity of $\log\det$ then applies. Applying this interpolation at the midpoint to a body and its reflection in $e^\perp$ gives Steiner symmetrization in direction $e$. In case of equality,
$$
 D^2g=-D^2 f
 \quad\text{a.e. where either matrix is positive definite}. \tag{2}
$$

Take any maximizer $P\subseteq K$. Steiner symmetrizations in **horizontal** directions preserve containment in $K$, the height range $[a,b]$, the volume of each horizontal section and maximality. The closure of all finite sequences of these operations on $P$ contains a rotational body $P^*$. Indeed this is a compact family of full-dimensional convex bodies of the same volume. It is closed under each such symmetrization, by continuity: an interior-point homothety sandwich for Hausdorff-close convex bodies and monotonicity of Steiner symmetrization give continuity, since dilation commutes with symmetrization with its center projected to the symmetry plane. Minimize $\int |x|^2\,dx\,dt$ on this family. Symmetrizing in any horizontal direction strictly decreases the integral unless the body already has that symmetry, by the second moment of intervals and continuity of the graphs on the interior of their projection. The minimizer therefore has centered round sections.

The limit $P^*$ is a maximizer by upper semicontinuity. At every $a<t<b$ its section has the same volume as $P_t=\{x:(x,t)\in P\}$. Indeed sections through interior heights converge in Hausdorff distance: approximate points and correct small height errors by mixing with a point at the top or bottom, while the outer limit follows by compactness. For a fixed body the sections vary continuously even at the two ends by the same blending argument, so the assertion extends to the endpoints.

We need the following local consequence:
$$
 \Omega(P\cap\{s\le t\le u\})=
 \Omega(P^*\cap\{s\le t\le u\})\qquad(a<s<u<b). \tag{3}
$$
Each horizontal symmetrization commutes with cutting down to this slab. The slab intersections converge to the corresponding intersection for the limit by convexity, since their interiors are nonempty and the cutting planes are interior levels. Thus the right side is at least the left by upper semicontinuity and (1). The same holds on the two complementary slabs cut at $s,u$. The new faces are flat and section rims at interior heights have zero surface measure, so these three affine areas sum to the total on each body. The totals agree, proving (3).

## 3. Regularity of any maximizing round profile

Write $P_t^*=r(t)B_m$. The profile $r$ is continuous and concave on $[a,b]$, positive in the interior, and $r\le R$. Write $\mu=-r''$ as a nonnegative locally finite measure on $(a,b)$ and let $F$ be its Lebesgue density. The usual surface-of-revolution formula gives
$$
 \Omega(P^*)=|\mathbb S^{m-1}|\int_a^b r^\alpha F^q\,dt,\qquad
 \alpha=\frac{d(d-2)}{d+1}>0. \tag{4}
$$
Indeed the parametrization $(r(t)\theta,t)$ is locally Lipschitz in the open interval and has area factor $r^{d-2}\sqrt{1+(r')^2}$. At points of second-order expansion its Gauss curvature is $F/(r^{d-2}(1+(r')^2)^{(d+1)/2})$. The end faces contribute zero. In particular (4) also holds on each interior height band.

First $F>0$ almost everywhere. A small positive multiple $v$ of $(t-a)(b-t)$ is at most $R$, by the linear tent lower bound from concavity and positivity at the midpoint. For $r_\epsilon=(1-\epsilon)r+\epsilon v$ the original integrand is retained with factor at least $(1-\epsilon)^{\alpha+q}$. If $F=0$ on a set of positive measure, on a compact subinterval meeting this set in positive measure there is an additional gain at least $c\epsilon^q$ for $0<\epsilon\le1/2$, since $r$ there is bounded below and $-v''>0$. This contradicts maximality for small $\epsilon$.

Next there is no singular part of $\mu$ in the open interval. Otherwise restrict that part to a compact subinterval of positive mass $M$, writing the restriction as $\tau$. Spread each unit at $z$ uniformly over $[z-\epsilon,z+\epsilon]$, giving a density $G_\epsilon$ of total mass $M$ supported in a fixed larger compact interval $J\subset(a,b)$. Put
$$
 w_\epsilon(t)=\tfrac12\int\left[
 \frac1{2\epsilon}\int_{-\epsilon}^{\epsilon}|t-z-s|\,ds-|t-z|
 \right]d\tau(z).
$$
This function is nonnegative by convexity, vanishes off $J$, is at most $M\epsilon/2$ and has distributional second derivative $G_\epsilon\,dt-\tau$. Consequently $\tilde r=r-w_\epsilon$ stays nonnegative for small $\epsilon$, is concave, and is at most $R$. Its curvature density is $F+G_\epsilon$. The loss from replacing $r^\alpha$ by $\tilde r^\alpha$ against $F^q$ is $O(M\epsilon)$ because $r$ is bounded below on $J$ and $F^q$ is integrable there. The gain against $\tilde r^\alpha$ is at least
$$
 c\int_J G_\epsilon(F+G_\epsilon)^{q-1}\,dt
 \ \ge\ cM\left(\frac{\int_J F\,dt+M}{2\epsilon}\right)^{q-1}. \tag{5}
$$
For the first inequality use the tangent line of the concave power at $F+G_\epsilon$ on $\{G_\epsilon>0\}$. For the second integrate the averages centered at $z$ against $\tau$ and apply Jensen to the convex decreasing power $q-1$ on each such interval, with truncation by adding a positive constant and then taking a limit if needed. The bound is of order $\epsilon^{1-q}$ and strictly dominates the loss. This contradiction proves local absolute continuity of $\mu$, so $r'$ is locally absolutely continuous and strictly decreasing, as claimed.

## 4. Uniqueness among round competitors

For two rotational maximizers $P_i$ let $\rho_i>0$ be the largest radius of their respective sections. Their horizontal projections are $\rho_i B_m$. Scale horizontally by factors $1/\rho_i$, average the corresponding top and bottom graphs over the now common projection, and scale horizontally back by $\rho_s=(1-s)\rho_0+s\rho_1$. The resulting convex body $M_s$ is contained in $K$, since at each normalized horizontal coordinate it consists of convex combinations of points in the two original bodies. By (1) and the scaling law,
$$
 \Omega(M_s)\ \ge\
 \rho_s^\beta\left[(1-s)\frac{\Omega(P_0)}{\rho_0^\beta}
                   +s\frac{\Omega(P_1)}{\rho_1^\beta}\right],
 \qquad \beta=\frac{m^2}{d+1}. \tag{6}
$$
Strict convexity of $z^{-\beta}$ forces $\rho_0=\rho_1$. There must then be equality in graph concavity.

For each normalized body each of the two graph Hessians with convex sign is almost everywhere either zero or positive definite. On the flat end disks it is zero. Off the end disks the curved side has positive Gauss curvature almost everywhere by §3, hence the same holds at almost every point of the corresponding open graph by projection of surface-null sets. The transition circles have measure zero. Equality in (1)'s concavity argument now gives equality of the corresponding Hessians almost everywhere. For radial functions of the horizontal coordinate $x$, the angular eigenvalue is the radial derivative divided by $|x|$ and there is at least one angular direction since $m\ge2$. Thus the corresponding radial derivatives agree almost everywhere, and by local Lipschitz continuity the graphs differ by constants. At the rim the vertical chord consists of just one point because $r'$ is strictly decreasing, so the two constants are equal, by compactness and one-sided continuity at this singleton. The bodies are vertical translates.

A nonzero translation is impossible. Otherwise the convex hull of the two translates lies in $K$ and is obtained by adding a nondegenerate vertical segment to one of them. It retains both graph Hessians and hence the entire affine area by (1). But its maximal radius is attained throughout a nondegenerate interval, contradicting §3. This proves uniqueness among round maximizers. In particular all maximizers have the same horizontal section volumes and the same height interval, by §2.

## 5. Chord rigidity on almost every horizontal section

Return to an arbitrary maximizing $P$. At regular boundary points with height in $(a,b)$ let $\nu=(\nu_h,\nu_t)$ be its outer unit normal. Then $\nu_h\ne0$: a vertical supporting normal would give an extreme height. The tangential gradient of height has length $|\nu_h|$. The coarea formula on the Lipschitz boundary and (3)–(4) imply, for almost every interior height,
$$
 \int_{\partial P_t}\frac{\kappa_P(x,t)^q}{|\nu_h(x,t)|}\,d\mathcal H^{m-1}(x)
 =|\mathbb S^{m-1}|r(t)^\alpha F(t)^q>0. \tag{7}
$$
Here $\partial P_t$ is the boundary within the horizontal space. At such heights the full boundary is twice differentiable at surface-almost every point of this section, again by coarea, and the horizontal normal of the section is parallel to $\nu_h$. These statements refer to second-order expansions, not classical smoothness of $P$.

For every horizontal unit vector $e$, equality holds in the Steiner inequality for $P$. For a chord parallel to $e$ with top $x$ and bottom $y$ in the **same** section, the two graph Hessians in (2) have equal determinants whenever either is positive definite, for almost every parameter in the projection. The graph curvature formula then gives
$$
 \frac{\kappa_P(x,t)^q}{|\nu_h(x,t)\cdot e|}
 =
 \frac{\kappa_P(y,t)^q}{|\nu_h(y,t)\cdot e|}. \tag{8}
$$
Indeed each side is the corresponding determinant to the power $q$. In particular positivity transfers across such chords. By Fubini, for almost every interior height this holds for almost every horizontal line parameter $(e,z)$, $e\in\mathbb S^{m-1}$, $z\in e^\perp\subset\mathbb R^m$, with $z$ in the interior projection of the section, whenever either endpoint has positive curvature. To see the parameter range, the interior of a projected section at an interior height is the slice there of the interior projection of $P$, by convexity. The line parameters can be handled in local smooth orthonormal frames on the sphere. All conditions may be taken measurable: chord endpoints are given by extrema on compact fibers, and differentiability and second-order expansion conditions can be tested on countable dense subsets of local graph domains.

Fix a height where these conclusions and (7) hold, and put $C=P_t$. In passing from line parameters to boundary pairs, the map
$$
 (x,y)\longmapsto \big(e=(x-y)/|x-y|,\ z=x-(x\cdot e)e\big)
 \tag{9}
$$
has nonzero tangential Jacobian on pairs of distinct regular points where the chord is transverse at both ends. In fact a tangent vector in its kernel has $de=dz=0$, forcing both endpoint differentials to be parallel to $e$ and hence zero. Domain and range have dimension $2(m-1)$. The map is smooth off the diagonal in ambient coordinates, so the area formula on boundary charts, locally away from the diagonal, shows that a null set of line parameters pulls back to a product surface-null set of these transverse pairs.

Points $x$ with strictly positive full curvature have positive section surface measure by (7). At each such twice differentiable point the positive second fundamental form prevents any nontrivial boundary segment issuing from $(x,t)$. Hence the chord to any other regular point of $\partial C$ is transverse at both ends: tangency at either would put the entire segment in a support plane. Its projection parameter is interior. Applying (8) and (9), then Fubini, shows that almost every $y\in\partial C$ has positive full curvature. In particular (8) applies to almost every ordered pair in $\partial C\times\partial C$. With
$$
 p_x=\nu_h(x,t)/\kappa_P(x,t)^q
$$
we conclude
$$
 (p_x+p_y)\cdot(x-y)=0\qquad\text{for almost every pair}. \tag{10}
$$
The opposite signs of the two normal projections on the directed chord give the plus sign.

We spell out why this forces $C$ to be an ellipsoid. Choose $m+1$ affinely independent good anchors $y_i$ for which (10) holds for almost all $x$. This is possible since a full surface measure subset is dense in $\partial C$. Subtracting the equation for $y_0$ from the others gives
$$
 p_x\cdot(y_i-y_0)=(p_{y_i}-p_{y_0})\cdot x-p_{y_i}\cdot y_i+p_{y_0}\cdot y_0 .
$$
Thus $p_x=Ax+b_0$ almost everywhere. With this substitution (10) extends by continuity to all boundary pairs. Taking independent differences in $x$ and $y$ shows $(x-x')^t(A-A^t)(y-y')=0$; boundary differences span, so $A$ is symmetric. Hence $x^tAx+2b_0\cdot x$ is a constant $c$ on $\partial C$.

Translate the origin into the interior, updating $b_0,c$ accordingly. On a line with endpoints $\rho_+u,-\rho_-u$ we have $u^tAu=c/(\rho_+\rho_-)$. For an endpoint $x=\rho_+u$ where $p_x$ is a positive outer conormal,
$$
 0<p_x\cdot x=\rho_+(\rho_++\rho_-)u^tAu/2.
$$
This gives $c>0$ and hence $A>0$ in all directions. The quadratic level set bounds an ellipsoid and its two radial endpoints on every line through zero agree with those of $C$, proving the assertion.

## 6. Dependence of the ellipsoids on height

By continuity of the sections on $(a,b)$, all of them, not just almost all, are ellipsoids. Indeed their centers and their symmetric shape matrices are bounded on compact subintervals and the limiting volume is positive. Write uniquely
$$
 P_t=c(t)+r(t)Q(t) B_m,
 \qquad Q(t)=Q(t)^t>0,\quad\det Q(t)=1,
$$
using the section volumes found in §2. The parameters are locally Lipschitz: for any fixed horizontal $v$ the support $h_{P_t}(v)$ is concave in $t$. Its odd part gives $v\cdot c(t)$ and the square of its even part gives $r(t)^2v^tQ(t)^2v$. Finitely many basis vectors and their sums recover the entries, and square root is smooth on positive definite matrices.

Fix a horizontal direction $e$. At almost every parameter $(z,t)$ in the interior projection, $z\in e^\perp$ horizontal, the chord endpoints have positive full curvature. Indeed the null exceptional sets in the sections found in §5 project to null sets and we may integrate over $t$. Thus the **whole Hessian**, not just the determinant, of the chord midpoint coordinate $m_e=(f+g)/2$ vanishes almost everywhere by (2). For $D(t)=Q(t)^{-2}$, solving the quadratic in the chord coordinate gives
$$
 m_e(z,t)=\frac{e^t D(t)c(t)}{e^t D(t)e}
             -\frac{e^t D(t)z}{e^t D(t)e}
          =b_e(t)+a_e(t)\cdot z . \tag{11}
$$
The coefficients are locally Lipschitz. On a short height interval they are linear combinations of values of $m_e$ on fixed affinely independent horizontal projection coordinates within a common open ball, so they are also differences of convex functions of one variable and have second-order expansions almost everywhere. At such heights the mixed entries of the Hessian in (11) are $a_e'(t)$. Fubini thus gives $a_e'=0$ almost everywhere, hence $a_e$ is constant. This argument works separately for every $e$.

It follows that $D(t)e/(e^tD(t)e)$ is independent of $t$ for every $e$: the horizontal projection perpendicular to $e$ is fixed by (11) and the component along $e$ is one. Therefore $D(s)^{-1}D(t)$ takes every vector to a parallel vector, hence is scalar. The determinant condition makes it the identity. Write the common matrix as $D=Q^{-2}$.

For every horizontal $v$ both functions $\pm v\cdot c(t)+r(t)|Qv|$ are concave. Therefore the distributional second derivative of $v\cdot c$ is a signed measure bounded in absolute value by $|Qv|(-r'')$, locally absolutely continuous by §3. Since the pure height entry of the Hessian in (11) also vanishes almost everywhere, we have $e^tD c''(t)=0$ almost everywhere for each basis vector $e$. Thus $c$ is affine on the open interval, extending to the endpoints by continuity of the sections.

## 7. Eliminating residual affine motions

Containment in $R(t)B_m$ implies $r(t)\|Q\|_{\mathrm{op}}\le R(t)$ by widths. If $\|Q\|_{\mathrm{op}}>1$, the round maximizer can be enlarged horizontally by this factor, contradicting the affine-area scaling law. Since $\det Q=1$, we get $Q=I$. Thus
$$
 r(t)+|c(t)|\le R(t).
$$
Suppose the affine function $c$ is not identically zero. If it has no zero on $[a,b]$, we can add a small positive constant to $r$. If its only zero is an endpoint, we can add a small multiple of the distance from that endpoint, an affine function on the interval. Both changes preserve concavity and the curvature density and give a strict gain in (4).

If $c(t_0)=0$ at an interior point, $|c(t)|=\gamma|t-t_0|$ for $\gamma>0$. We cannot have $R(t_0)=r(t_0)$, since any supporting slope of the concave $R$ there would have to be at least $r'(t_0)+\gamma$ by the right-hand inequality and at most $r'(t_0)-\gamma$ by the left-hand one. Therefore $R-r$ is strictly positive throughout the compact interval, again allowing a constant increase. All cases are impossible, proving $c=0$. This proves Theorem 1 for arbitrary, not only round, competitors.

## 8. Affine mean curvature

We include the comparison for Theorem 2. Let $K$ be smooth as there. Write $S_K$ for its surface area measure, $h_K$ for its support function and $A_b=\nabla^2_{\mathbb S}b+bI$ on tangent spaces of the unit sphere. Put $B=A_{h_K}$, $f_K=\det B$, $\xi=f_K^{-1/(d+1)}$ and $p=d/(d+1)$. The first variation under support perturbation $h_K+\epsilon\varphi$ is
$$
 \frac{d}{d\epsilon}\Omega(K_\epsilon)\big|_{\epsilon=0}
 =p\int\varphi H_A\,dS_K,\qquad
 H_A=\operatorname{tr}(B^{-1}A_\xi). \tag{12}
$$
Indeed the support representation is $\Omega(C)=\int f_C^p\,du$ for the density of the absolutely continuous part of $S_C$, with $du$ spherical area. For smooth inputs differentiating gives $mp\int\xi\,dS(\varphi,K[m-1])$ in mixed area notation. By symmetry this is $mp\int\varphi\,dS(\xi,K[m-1])$, whose density formula follows by taking the first determinant derivative. Here $S(C[m])=S_C$ and $dV(L,C_1,\ldots,C_m)=\int h_L\,dS(C_1,\ldots,C_m)$ with $V$ mixed volume. Smooth functions on the sphere are differences of support functions by adding a large constant, so mixed area expressions apply also to $\varphi,\xi$. We use the standard mixed-volume identities and continuity, e.g. [Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Ch. 5](https://www.cambridge.org/core/books/convex-bodies-the-brunnminkowski-theory/400F6173EE613859F144E9598DDD8BDF).

The sign agrees with [Sheng–Trudinger–Wang, p. 2](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=2). For a lower graph $g$ a support variation compactly supported in a normal chart has graph velocity $\dot g=-\varphi(\nu)\sqrt{1+|\nabla g|^2}$, since the outer normal has last component $-1/\sqrt{1+|\nabla g|^2}$ and normal velocity equals the support variation. Differentiating the graph integral gives
$
 \frac1{d+1}\int (\det D^2g)^{-d/(d+1)}
                   (\operatorname{cof}D^2g)^{ij}\,\partial_{ij}\dot g\,dx.
$
Integrating by parts twice and using $\sqrt{1+|\nabla g|^2}\,dx$ as the graph area element yields (12) with
$$
 H_A=-\frac1d\partial_{ij}\big((\det D^2g)^{-d/(d+1)}
                               (\operatorname{cof}D^2g)^{ij}\big).
$$
Comparison on every chart gives the asserted identification. Negativity of $H_A$ somewhere permits a smooth nonpositive perturbation supported there with strictly positive derivative; small positive multiples preserve convexity by $B>0$ and give enclosed competitors. This proves necessity. This characterization of the sign by inward first variations is invariant under invertible affine changes: an invertible linear map transports arbitrary support perturbations by composing their one-homogeneous extensions with its transpose, preserving nonpositivity, and affine area is scaled by a fixed positive factor. We may thus assume $K$ rotational.

Suppose $H_A\ge0$. If a path of enclosed bodies $M_s\subseteq K$ has $(h_{M_s}-h_K)/s\to\psi$ uniformly as $s\downarrow0$, then
$$
 \limsup_{s\downarrow0}\frac{\Omega(M_s)-\Omega(K)}s
 \le p\int\psi H_A\,dS_K\le0 . \tag{13}
$$
For this, concavity of $x^p$ and positivity of $\xi$ give $\Omega(M_s)-\Omega(K)\le p\int\xi\,d(S_{M_s}-S_K)$, using nonnegativity of any singular part of $S_{M_s}$. Telescope in the $m$ repeated arguments and use symmetry to move $h_{M_s}-h_K$ into the integrand. The remaining signed measures $S(\xi,M_s[i],K[m-1-i])$, $0\le i<m$, converge weakly to $S(\xi,K[m-1])$ with uniformly bounded total variation by expressing $\xi$ as a fixed difference. This proves (13) by (12).

Apply the path in (6) with first body $K$ and second the rotational maximizer $P^*\subseteq K$. For clarity the support derivative hypothesis of (13) holds here. At each unit normal the support is the maximum of
$$
 (1-s)v\cdot x_0+s v\cdot x_1
$$
over the fixed compact set of pairs in the two bodies having the same normalized horizontal coordinate. The first body has a unique supporting point $x_0(v)$, continuous in $v$. The right derivative is the maximum of $v\cdot(x_1-x_0(v))$ over the matching fiber. It is continuous since the vertical fibers of $P^*$ vary continuously up to the projection rim, by interior graph continuity and the singleton chord there from §3. The derivative is a uniform lower bound on the difference quotients pointwise in $v$. For $v_j\to v$, $s_j\downarrow0$, pass to a limit of maximizing pairs: their first points tend to $x_0(v)$ and the upper limit of the quotients is bounded by the indicated maximum, by dropping the nonpositive first-point support error. This proves uniform convergence by compactness.

Putting $z=\rho_{P^*}/\rho_K\in(0,1]$, the lower derivative from (6) and the upper derivative from (13) give
$$
  \Omega(P^*)\le z^\beta(1+\beta(1-z))\Omega(K)\le\Omega(K)
$$
by convexity of $z^{-\beta}$. This proves sufficiency and finishes Theorem 2.

[^scope]: [Giladi, Huang, Schütt and Werner, §§1, 2 and 3](https://arxiv.org/pdf/1908.07897) study the constrained extremal affine areas, including existence and estimates for the inner quantity $IS_p(K)$. Here $p=1$ in their notation; the issue is uniqueness for the stated class of containers, not existence or a size estimate. [Trudinger and Wang, *The affine Plateau problem*, Theorem 2.1 and Lemma 2.3](https://arxiv.org/pdf/math/0405541#page=9) prove uniqueness for a variational problem on a **fixed graph domain** with boundary data and gradient constraints. They exclude singular Monge–Ampère mass there. In the present closed-body problem even the graph projection can vary, and the competing surfaces are not assumed to have fixed boundaries or matching contact sets.
