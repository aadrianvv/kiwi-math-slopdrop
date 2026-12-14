# Sharp stability for reciprocal polar volume along a shadow system

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r277.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Companion to [*Equality for the polar volume of a shadow system, without a primal-volume hypothesis*](PROOF.md) (called **Rigidity** below).

[Reisner, AIM workshop on Mahler's conjecture, Problem 22 (2010), p. 4](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=4) asks to quantify the shadow movement theorem, without prescribing a metric or a rate. We give an affine-invariant quantification of the [Meyer–Reisner theorem](https://arxiv.org/pdf/math/0606305#page=9), using a single relative deficit of reciprocal polar volume, with no hypothesis of near-affinity of the primal volume. The error in relative polar symmetric difference is of optimal square-root order. We also obtain a multiplicative inclusion estimate without claiming its exponent is optimal.

## 1. Statement

Let $n\ge2$ and let
$$
K_t=\overline{\operatorname{conv}}\{(X_j,y_j+t v_j):j\in J\}
\subset\mathbb R^{n-1}\times\mathbb R,\qquad 0\le t\le1,
$$
be a bounded shadow system of convex bodies with nonempty interiors. Write
$$
K^*=(K-s(K))^\circ,\quad F(K)=1/|K^*|,\quad
f_i=F(K_i),\quad f(t)=(1-t)f_0+t f_1,
$$
where $s$ denotes the Santaló point. Use the balanced time and deficit
$$
t_*=\frac{f_0}{f_0+f_1},\qquad \epsilon=1-\frac{F(K_{t_*})}{f(t_*)}.
$$
Equivalently one can use $\sup_t(1-F(K_t)/f(t))$, which lies between $\epsilon$ and $2\epsilon$.

**Theorem.** There are constants $\epsilon_n>0,C_n<\infty$ depending only on the dimension. If $\epsilon\le\epsilon_n$, there is one affine movement
$$
A_t(X,y)=\big(X,(f(t)/f_0)y+t\ell(X)\big),
\qquad \ell:\mathbb R^{n-1}\to\mathbb R\text{ affine},
$$
such that for $M_t=A_t K_0$ and $q_t=A_t s(K_0)=s(M_t)$, simultaneously for every $0\le t\le1$,
$$
\frac{|K_t^*\triangle M_t^*|+
|(K_t-q_t)^\circ\triangle M_t^*|}{|M_t^*|}
\le C_n\sqrt{\epsilon}.
\tag{1}
$$
In particular $q_t\in\operatorname{int}K_t$. Moreover, with $\eta=C_n\epsilon^{1/(2n)}<1$,
$$
(1-\eta)(M_t-q_t)\subset K_t-q_t\subset (1+\eta)(M_t-q_t).
\tag{2}
$$
The exponent $1/2$ in (1) is optimal in each dimension, even for the first term alone, even for centrally symmetric bodies, and even allowing any affine image of $K_0$ at the final time in that term.

All implicit constants below are dimensional. No control of the ratio $f_1/f_0$ or speeds of generators is required. Estimates concern the bodies, not redundant generators and not a classification of extremizers of a volume product.

## 2. Normalization and comparisons

Apply a common horizontal affine change of coordinates, putting the common projection $D$ between the horizontal unit ball and its $n$-fold dilate by John's theorem. Recompute $f_i$ in these coordinates: they change by a common factor. Both the statement and the specified form of the maps are invariant under this change.

Choose affine functions $\ell_i$ such that the two endpoint bodies in the normalization
$$
\tau=\frac{t f_1}{f(t)},\qquad
B_\tau=\left\{\left(X,\frac{y-(1-t)\ell_0(X)-t\ell_1(X)}{f(t)}\right):(X,y)\in K_t\right\}
\tag{3}
$$
are contained in a fixed ball. Indeed, take a John ellipsoid $E$ of each endpoint, with $E\subset K_i\subset nE$ about its center. Its vertical chord midpoints form an affine graph, defining $\ell_i$. Its maximum half-height $H$ satisfies $|E|\asymp H$ since its projection has volume comparable to one. Also $F(K_i)\asymp |E|$ by affine covariance and monotonicity of $F$. For monotonicity, maximize $1/|(K-p)^\circ|$ over interior $p$, and use inclusion at fixed $p$. This proves the claimed bound using $nE$.

The $B_\tau$ are again a shadow system: the normalized coordinates of each generator interpolate its two normalized endpoints with weights $1-\tau,\tau$. Thus all are bounded by the same radius. We have
$$
F(B_\tau)=F(K_t)/f(t),\qquad F(B_0)=F(B_1)=1.
$$
Since $t_*$ gives $\tau=1/2$, convexity of $F$ along shadow systems (**Rigidity**, §3) implies
$$
1-2\epsilon\le F(B_\tau)\le1
\tag{4}
$$
by interpolation between $\tau$ and the farther endpoint to bound the midpoint. This also proves the equivalent-deficit assertion. In view of (3), it suffices to find in these coordinates one movement $(X,y)\mapsto (X,y+\tau m(X))$ for an affine $m$. In fact, on returning to $K_t$ the vertical addition relative to $(f(t)/f_0)y$ becomes
$t(\ell_1-(f_1/f_0)\ell_0+f_1m)$.
The comparisons at each time are invariant under the same affine change applied to both bodies at that time.

Here and below uniformly bounded convex bodies with $F$ bounded below by a positive constant have uniformly deep Santaló points. More generally, suppose $p$ is interior and
$$
V(K,p)=|(K-p)^\circ|=\frac1n\int_{S^{n-1}}(h_K(u)-p\cdot u)^{-n}\,du
$$
is bounded above. Then $(K-p)^\circ$ contains a fixed ball around zero and is uniformly bounded: take the cone from any of its points to a central perpendicular disk of this ball. This proves uniform interior depth. On such bounded bodies the Hessian $D_p^2V$ is bounded below by a fixed positive multiple of the identity everywhere inside, by differentiating the integral and bounding $h_K-p\cdot u$ above. At uniformly deep points this Hessian is bounded above as well.

For bodies $G,H$ in this class put
$$
d(G,H)=\int_{S^{n-1}}|h_G-h_H|\,du .
$$
We record two comparisons:
$$
d_{\rm Haus}(G,H)\lesssim d(G,H)^{1/n},
\quad
F(H)-F(G)\asymp d(G,H)\quad\text{if }G\subset H.
\tag{5}
$$
The first follows from uniform Lipschitz bounds on support functions by integrating over a cap about a maximum of the absolute difference. For the lower bound in the second evaluate $1/V$ for both bodies at $s(G)$; the difference is at least a constant times $d(G,H)$ by the integral and the uniform bounds on the supports and polar volumes there. For the upper bound, if $d$ is sufficiently small, $s(H)$ is uniformly deep in $G$ by the first estimate. Evaluate there instead and use the bounded derivative of the negative power on this range. Otherwise the upper bound is automatic from boundedness.

## 3. Stability of the two charts

Apply the balancing construction of **Rigidity**, §§1 and 3, at $\tau=1/2$ to the normalized shadow. In detail let
$p_{1/2}=s(B_{1/2})=(c,r_{1/2})$
and take interior $p_i=(c,r_i)$ of $B_i$, $i=0,1$, with $r_{1/2}=(r_0+r_1)/2$ and equal ratios of upper to lower polar half-volumes at $p_0,p_1$. Put
$$
c_i=1/V(B_i,p_i),\quad C=(c_0+c_1)/2,\quad \lambda=c_1/(2C).
$$
By **Rigidity**, (6), and $F(B_i)=1$,
$$
1-\epsilon\le C\le1,\quad 1-2\epsilon\le c_i\le1,\quad
|\lambda-1/2|\lesssim\epsilon .
\tag{6}
$$
In particular the $p_i$ are uniformly deep. Since $V(B_i,p_i)-V(B_i,s(B_i))\lesssim\epsilon$, the lower Hessian bound gives
$|p_i-s(B_i)|\lesssim\sqrt\epsilon$.

Let
$$
L_i=\{(X-c,(y-r_i)/c_i):(X,y)\in B_i\},\qquad P_i=L_i^\circ
$$
and similarly use $C$ at the midpoint. All these bodies contain a fixed ball around zero and are uniformly bounded. Furthermore
$$
\left|\int_{P_i}z\,dz\right|\lesssim\sqrt\epsilon .
\tag{7}
$$
Indeed, $\nabla_p V(B_i,p_i)=(n+1)\int_{(B_i-p_i)^\circ} z\,dz$ and this gradient vanishes at $s(B_i)$. Apply the upper Hessian bound along their segment and the bounded linear change to $P_i$.

For $\sigma=\pm1$ write $U_i(z)=h_{L_i}(z,\sigma)$ and $U(z)=h_{L_{1/2}}(z,\sigma)$, $z\in\mathbb R^{n-1}$. On this chart
$$
\int U_i^{-n}=m_\sigma\asymp1\quad (i=0,1),\qquad
U((1-\lambda)z+\lambda w)
\le (1-\lambda)U_0(z)+\lambda U_1(w).
$$
The equality of integrals follows from the equal ratios and $|P_i|=1$; the pointwise inequality follows by taking support suprema on the moving generators. Thus $\int U^{-n}\ge m_\sigma$. The sum of the two excesses is $n(C/(1-\epsilon)-1)=O(\epsilon)$.

To eliminate any dependence of stability constants on variable weights, replace $z,w$ in the last inequality by $z/[2(1-\lambda)],w/(2\lambda)$. By homogeneity and boundedness of $L_i$, this gives
$$
U((z+w)/2)-C'\epsilon\le (U_0(z)+U_1(w))/2
$$
with a dimensional $C'$. Indeed the endpoint expression $(1-\lambda)U_0(z/[2(1-\lambda)])$ is $h_{L_0}(z/2,(1-\lambda)\sigma)$, whose vertical coordinate differs from the one in $U_0(z)/2$ by $O(\epsilon)$ independently of $z$; the other endpoint is identical in form. The left-hand chart $U-C'\epsilon$ stays positive and comparable to $1+|z|$; its negative $n$th power integrates to at most $m_\sigma+O(\epsilon)$ by the mean value theorem.

Apply [Figalli, van Hintum and Tiba, Theorem 1.6 and footnote 4, arXiv:2501.04656v1, p. 4](https://arxiv.org/pdf/2501.04656v1#page=4) to the integrable functions
$U_0^{-n},U_1^{-n},(U-C'\epsilon)^{-n}$.
Their dimension is $n-1$, their weight is $1/2$, and the power parameter is $-1/n>-1/(n-1)$. The preceding inequality is exactly their pointwise hypothesis. This statement is unchanged in [version 2, Theorem 1.6](https://arxiv.org/pdf/2501.04656v2#page=4). In particular no bounded-support assumption or finite first moment is needed. By the triangle inequality there is $a_\sigma\in\mathbb R^{n-1}$ with
$$
\int |U_1(z+a_\sigma)^{-n}-U_0(z)^{-n}|\,dz\lesssim\sqrt\epsilon .
$$
Using the ray parametrization $(u,w)=\rho(z,\sigma)$ as in **Rigidity**, this integral is exactly
$$
n\,|P_1^\sigma\triangle S_\sigma P_0^\sigma|,\qquad
P_i^\sigma=P_i\cap\{\sigma w\ge0\},\qquad
S_\sigma(u,w)=(u+|w|a_\sigma,w).
\tag{8}
$$

Both translations are uniformly bounded. Indeed $P_0^\sigma$ contains a region of fixed positive volume with $|w|$ bounded below and $|u|$ bounded above. If $|a_\sigma|$ is too large this whole region maps outside $P_1$, contradicting (8) for small $\epsilon$. Thus moment errors from (8) are $O(\sqrt\epsilon)$ too. Set
$I_\sigma=\int_{P_0^\sigma}|w|\,du\,dw\asymp1$.
By (7), $I_+-I_-=O(\sqrt\epsilon)$; by subtracting horizontal moments in (7) using (8),
$I_+ a_++I_-a_-=O(\sqrt\epsilon)$. Hence $a_-=-a_++O(\sqrt\epsilon)$.
Putting $a=a_+$, one obtains a single shear
$$
S(u,w)=(u+w a,w),\qquad |P_1\triangle SP_0|\lesssim\sqrt\epsilon .
\tag{9}
$$
Indeed on the lower half the change is a horizontal translation of size $O(\sqrt\epsilon)$ on each slice. Its integrated symmetric difference has that order by slicing the bounded convex slices again along the translation direction.

By polar coordinates on the sphere and uniform inner and outer radii,
$|G^\circ\triangle H^\circ|\asymp d(G,H)$ for such origin-centered bounds on $G,H$: integrate $|h_G^{-n}-h_H^{-n}|/n$. Thus (9) gives
$d(L_1,S^{-\top}L_0)\lesssim\sqrt\epsilon$.
Undoing the endpoint center changes and vertical scales gives
$$
d(B_1,N_1)\lesssim\sqrt\epsilon,\quad
N_\tau=\{(X,y+\tau m(X)):(X,y)\in B_0\},\qquad
m(X)=r_1-r_0-a\cdot(X-c).
\tag{10}
$$
Here replacing $c_1/c_0$ and $c_1$ by 1 costs $O(\epsilon)$ in support norm by (6) and boundedness. The distance $d$ changes by at most a constant factor under uniformly bounded and uniformly invertible linear maps: support functions transform by transpose, and the spherical map $u\mapsto Tu/|Tu|$ has Jacobian $|\det T|/|Tu|^n$.

## 4. One movement works at every time

The linear part of the movement in (10) is $T_\tau=I-\tau e_n(a,0)^\top$; in particular $T_\tau^{-\top}$ depends affinely on $\tau$ and preserves the last coordinate. Therefore
$$
h_{B_\tau}(T_\tau^{-\top}u)
\le (1-\tau)h_{B_0}(u)+\tau h_{B_1}(T_1^{-\top}u)
$$
by evaluating on each moving generator. For $N_\tau$ the corresponding relation is equality. Subtract and integrate positive parts, using the bounded spherical change of variables, to get
$$
\int (h_{B_\tau}-h_{N_\tau})_+\,du\lesssim\sqrt\epsilon .
$$
For $W_\tau=\operatorname{conv}(B_\tau\cup N_\tau)$ this is precisely $d(W_\tau,N_\tau)$. The bodies $N_\tau,W_\tau$ are uniformly bounded and $F(W_\tau)\ge F(N_\tau)=1$. By (5),
$F(W_\tau)\le1+O(\sqrt\epsilon)$. Thus by (4) and (5) again,
$$
d(W_\tau,B_\tau)\lesssim\sqrt\epsilon,\qquad
d(B_\tau,N_\tau)\lesssim\sqrt\epsilon .
\tag{11}
$$
No constant deteriorates at either endpoint.

Put $q=s(N_\tau)$. By (5) and (11), the Hausdorff error is $O(\epsilon^{1/(2n)})$. Since $N_\tau-q$ contains a fixed ball, this implies (2) in normalized coordinates. In particular $q$ is uniformly deep in both bodies, so the polar-coordinate formula gives (1) for the term with common center. To replace $q$ by $s(B_\tau)$ in the first polar, use the integral formula for $\nabla_p V$ at $q$: its values for the two bodies differ by $O(d(B_\tau,N_\tau))$ by uniform depth. One of them is zero, so the Hessian lower bound gives $|q-s(B_\tau)|\lesssim\sqrt\epsilon$. The same polar-coordinate formula now gives the remaining term. Undo (3) to conclude.

## 5. Sharpness

For $\delta>0$ small use the Euclidean unit ball $B$ and the shadow
$$
K_t=\{(X,y+t\delta X_1^3):(X,y)\in B\}.
$$
These images are convex: the upper fiber function of the ball has Hessian at most $-I$ on the open projected ball, and the lower one at least $I$, whereas the added function has Hessian norm at most $6\delta$. Continuity gives the closed-domain assertion. The bodies are centrally symmetric, so their Santaló points are zero. Uniformly on the sphere and in $t$,
$$
h_{K_t}(u)=1+t\delta\,u_nu_1^3+O(\delta^2).
$$
In fact the objective at a source point $z\in B$ loses at least $|z-u|^2/2$ in the linear term against its value at $u$ and can gain at most $3\delta|z-u|$ in the perturbation. Since the displayed first variation integrates to zero, $F(K_t)=F(B)+O(\delta^2)$ and $\epsilon=O(\delta^2)$.

We claim that the first ratio in (1) at $t=1$ is at least $c_n\delta$ for **every** ellipsoid in place of $M_1$. Otherwise take a sequence $\delta\downarrow0$ and ellipsoids $E$ with $|K_1^*\triangle E^*|/|E^*|=o(\delta)$. The volumes then converge to $|B|$, and the centered ellipsoids $E^*$ converge to $B$ in symmetric difference. Their shortest semiaxes are bounded below: otherwise a thinning slab would miss a fixed portion of $B$. The upper volume bound then bounds their longest axes. Hence the centered primal ellipsoids have uniform inner and outer radii and, with positive definite symmetric matrices $Q$,
$$
\left\|\sqrt{u^\top Q u}-1-\delta u_nu_1^3\right\|_{L^1(S^{n-1})}=o(\delta)
$$
by polar coordinates. Multiplying the difference of the square root and 1 by the bounded sum shows $\|u^\top(Q-I)u\|_1=O(\delta)$, whence $\|Q-I\|=O(\delta)$ by equivalence of norms on a finite-dimensional space. Along a subsequence $(Q-I)/(2\delta)$ converges to a symmetric $Q'$, giving $u^\top Q'u=u_nu_1^3$ on the sphere. This is impossible already on the circle spanned by the first and last axes, where the right side has a nonzero fourth harmonic. This proves the lower bound and optimality.
