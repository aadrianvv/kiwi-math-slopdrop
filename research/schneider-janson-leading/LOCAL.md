# The local Schneider minimum at every order

Research draft. Proposed proof, pending independent review.

## 1. Statement

For a convex body $K$ in $\mathbb R^n$ let
$$
 D_m K=\{(p_0-p_1,\ldots,p_0-p_m):p_0,\ldots,p_m\in K\},
 \qquad \delta_m(K)=|D_mK|/|K|^m .
$$
Thus $D_mK$ describes the translations under which $m+1$ copies of $K$ have common intersection. Write $B=B_2^n$, $N=mn$,
$$
 F(K)=|D_mK|,\qquad G(K)=\delta_m(K)/\delta_m(B).
$$

**Theorem.** For every $n\ge3,\ m\ge2$ there are constants $b,c>0$ depending only on $n,m$ with the following property. Normalize $K$ by an affine transformation so that its centroid is zero, its covariance is scalar and its radial function $\rho=1+g$ has spherical mean one. If $\|g\|_\infty\le b$, then
$$
 G(K)-1\ \ge\ c\|g\|_{H^1(S^{n-1})}^2 .
 \tag{1}
$$
In particular the ellipsoid is the strict local minimum modulo affine transformations, in Hausdorff topology. There is no regularity assumption on $K$.

The normalization is continuous and unique up to orthogonal transformation: center, apply the inverse square root of covariance, then scale. The quotient $G$ is affine invariant. This addresses the local case of [Schneider's higher difference-body conjecture](https://arxiv.org/pdf/2503.06191), not its global version. The polar difference-body result of Haddad–Langharst–Livshyts–Putterman is distinct. No projection-volume conjecture or recent preprint on it is needed here.

We compute the ball Hessian by the contacts of a translating copy of $K$. A pairing of minors and a one-variable equation give its spectral gap. To get from this to (1) we must exclude sequences that lose energy in weak $H^1$ limits. The gap alone would not justify a second-order expansion along such sequences. A shift transverse to a triangle of contacts supplies the missing bound.

Spherical integrals use probability measure; $H^1$ has squared norm $\int(f^2+|\nabla f|^2)$. Constants may depend on $n,m$.

## 2. Active charts and first derivative

Suppose first that $K$ is smooth with positive curvature and contains zero in its interior. Its support function is $h$,
$$
 p(u)=h(u)u+\nabla h(u),\qquad A(u)=\nabla^2h(u)+h(u)I>0
$$
on the tangent space $u^\perp$. The derivative of $p$ on that space is $A$.

Push volume on $D_mK$ radially to its boundary to get a measure $\zeta_K$ of mass $F(K)$. At a boundary tuple realize its differences with points in $K$. The realization is unique: two distinct ones differ by common translation, so their midpoint puts every point in the interior by strict convexity. The outward normals of the boundary points have zero in their convex hull, since otherwise a common translation into the interior is possible. Conversely such normals certify that the tuple is on the boundary: a larger dilate of its differences could not fit, by averaging the normal inequalities with balancing weights.

Take a minimal set $I$ of labels balancing zero. In label order denote the active normals by $u_1,\ldots,u_k$, the points by $p_i=p(u_i)$, and use $j\notin I$ for the other labels. Thus $k=d+1$, $1\le d\le \min(n,m)$; the normals form a simplex enclosing zero in its relative interior in a $d$-plane $E$ through zero. Write
$$
 \Delta=|\det(1,u_i^t)_{i=1}^k|,\quad
 \sum_i\lambda_i u_i=0,\quad \sum_i\lambda_i=1,\quad
 a=\sum_i\lambda_i h_i,\qquad h_i=h(u_i),\quad A_i=A(u_i).
$$
Here $\lambda_i>0$ and we use orthonormal coordinates in $E$. Put $P$ for orthogonal projection to $E^\perp$.

Up to a positive factor depending only on $n,m,k$, the chart measure is
$$
 d\zeta_K =
 \Delta^{n-d+1}a
 \bigg(\prod_i\det A_i\bigg)
 \det_{E^\perp}\bigg(\sum_i\lambda_i P A_i^{-1}|_{E^\perp}\bigg)
 \,dE\,\prod_i d\sigma_E(u_i)\prod_{j\notin I}dp_j .
 \tag{2}
$$
The domain is the indicated simplex condition with other points in the interior of $K$; $dE$ is invariant probability and $\sigma_E$ the uniform law on the sphere in $E$, including the discrete case. Empty determinants are one.

Indeed insert common translation $z$ and radial scale $s\in(0,1)$, with outputs $z+s p_i$ for all labels. Changing outputs to the first point and differences has determinant of absolute value one with a translation identity block. After removing $s^{N-1}$ from variables other than $z,s$ and eliminating inactive point blocks, the active differential is
$$
 dz+p_i\,ds+A_i(\xi_i+Lu_i),\qquad
 \xi_i\in E\cap u_i^\perp,\quad L:E\to E^\perp ,
$$
by a Grassmann graph chart orthonormalized at its origin. Normal rows $u_i\cdot dz_E+h_i ds$ have determinant of magnitude $\Delta a$ in $dz_E,ds$ by cofactor expansion. After eliminating these columns, factor $A_i$ from each tangent block and eliminate $\xi_i$. The remaining outputs are
$$
 P A_i^{-1}dz_{E^\perp}+Lu_i.
$$
For outputs $q+Lu_i$ the determinant would have magnitude $\Delta^{n-d}$, and $q$ would be recovered by averaging with $\lambda_i$. The actual map thus contributes $\Delta^{n-d}$ times the last determinant in (2). This proves the formula after radial integration. Charts with an additional boundary point besides $I$ give null sets, since with that constraint the parameters, including scale but omitting common translation, have dimension at most $N-1$ and the maps are smooth in local charts. With only $I$ active the parameters are unique. Every allowed size has positive mass, for instance by perturbing a regular simplex.

For support variation with velocity $f$,
$$
 F'(K)[f]=N\int\frac{\sum_i\lambda_i f(u_i)}{a}\,d\zeta_K.
 \tag{3}
$$
On a fixed chart solve $t h_i+u_i\cdot z=f(u_i)$ for $t\in\mathbb R$, $z\in E$, so $t$ is the fraction in (3). For a smooth variation of parameter $s$ at zero the largest relative scale allowed for the differences is $1+s t+o(|s|)$. The upper bound follows from the normal inequalities averaged with $\lambda_i$. For the lower bound the points $(1+s t)p_i+s z$ satisfy the moving boundary equations to first order, and other labels have strict slack. Subtracting $O(s^2)$ from the scale suffices for twice smooth variations since $u_i\cdot p_i=h_i>0$. Radial integration raises the scale to power $N$, and difference quotients are dominated by inclusions between homothetic copies with factors $1\pm C|s|$. This proves (3).

When the radial function rather than support has velocity $r$, use
$$
 f(u_i)=c_i r(v_i), \qquad v_i=\widehat p_i,\quad c_i=u_i\cdot v_i ,
 \tag{4}
$$
where the hat denotes unit direction. This follows by taking normal components of the radial motion.

## 3. Ball Hessian

Write $D=\Delta_S+n-1$ with $\Delta_S$ the spherical Laplacian, and $D_\perp f(u_i)=\operatorname{tr}_{E^\perp}(\nabla^2 f(u_i)+f(u_i)I)$. At $B$ the first variation of $G$ is zero by rotational invariance of (3) and scale invariance. The second variation is the same in support and radial variables, whose first-order change of coordinates is identity. Smooth finite-parameter variations admit these derivatives by (2)–(4) and ordinary differentiation (integrate out inactive points first).

Take support $1+s f$ for smooth mean-zero $f$. Denote by $\pi_k$ the probability of $k$ active points under $\zeta_B/F(B)$, and write $\mathbb E_k$ for expectation conditional on that size. In (3) the factor $a$ cancels, the inactive volume factors have zero first derivative, and the remaining determinants in (2) differentiate to give
$$
 \frac{G''(B)[f,f]}{N}
 =
 \sum_k\pi_k\left[
 \mathbb E_k\left\{\left(\sum_i\lambda_i f(u_i)\right)
                \left(\sum_j(D f(u_j)-\lambda_j D_\perp f(u_j))\right)\right\}
 -\int f Df
 \right].
 \tag{5}
$$
For the subtracted term use $|K|''/|B|=n\int f D f$ from the usual support variation of volume, or differentiate the surface integral of $f\det A$.

For degree $l\ge2$ put
$$
 \Lambda_l=l(l+n-2),\qquad \tau_l=\Lambda_l-(n-1)=(l-1)(l+n-1).
$$
Let $P_l$ denote the zonal polynomial of $S^{n-1}$ normalized at one. If $f$ is a degree-$l$ spherical harmonic of norm one in $L^2$, rotational averaging gives $\int f(Ru_i)f(Ru_j)\,dR=P_l(z_{ij})$ for $z_{ij}=u_i\cdot u_j$ by the addition formula. Distinct degrees have zero cross term. Differentiating in transverse directions at $u_j$ gives the averaged $f_i D_\perp f_j$ equal to
$$
 b_*(P_l(z_{ij})-z_{ij}P_l'(z_{ij})),\qquad b_*=n-d.
$$
Indeed directions in $E^\perp$ are perpendicular to both normals. Also $P_l'(1)=\Lambda_l/(n-1)$. Thus the bracket in (5) divided by $\tau_l$ is
$$
 H_{k,l}=\frac{b_*}{n-1}\mathbb E_k\sum_i\lambda_i^2
 -\mathbb E_k\sum_{i\ne j}\lambda_i P_l(z_{ij})
 -\frac{b_*}{\tau_l}\mathbb E_k\sum_{i\ne j}\lambda_i\lambda_j
 (P_l(z_{ij})-z_{ij}P_l'(z_{ij})).
 \tag{6}
$$
For degree two we have $\sum_k\pi_k H_{k,2}=0$ by affine invariance: trace-free symmetric linear deformations of $B$ give every degree-two velocity. Our goal is to compare the cross terms in (6) with those at degree two.

When $d=1$, the two points are antipodal and $H_{2,l}=0$ on even and $1$ on odd degrees. When $d=n$, $H_{n+1,l}=0$ for all $l\ge2$. To see the latter, in the $\Delta$-weighted chart each $\lambda_i$ cancels the determinant to give $|\det U_{\ne i}|$, where $U$ has rows $u_r^t$. Under independent sphere points, fix $u_i$ and average sign flips of all others; almost surely exactly one sign choice makes the simplex active, by the coordinates of $-u_i$ in that basis. For even $l$ no signs affect $P_l$, so integrating $u_i$ gives zero. For odd $l$ the chosen sign of $u_j$ is $-\operatorname{sgn}(v\cdot u_i)\operatorname{sgn}(v\cdot u_j)$ with $v$ a unit normal to the span of the other $n-1$ rows excluding $i,j$. The determinant contains $|v\cdot u_j|$ times a factor independent of $u_j$, leaving a linear function of $u_j$ against $P_l(u_i\cdot u_j)$. Orthogonality gives zero.

## 4. Pair law from the minors

Now $2\le d\le n-1$. Put $L=n-d+1=b_*+1$, $a_i=|\det U_{\ne i}|$. On the active simplex domain the cofactors of the first column of $(1,U)$ all have the same sign. Therefore
$$
 \Delta=\sum_i a_i,\qquad \lambda_i=a_i/\Delta .
$$
Expand $\Delta^L$ in (2) into monomials $\prod a_i^{\alpha_i}$ with their multinomial coefficients. In each term replace an accompanying $\lambda_i$ by $\alpha_i/L$, and for $i\ne j$ replace $\lambda_i\lambda_j$ by $\alpha_i\alpha_j/(L(L-1))$; these are the elementary multinomial moment identities after summation. Thus for the two ordered cross terms associated to a pair $i,j$ the integrand being subtracted in (6), times $L$, is
$$
 pP_l(z)+\frac{2U_*}{\tau_l}\big(P_l(z)-zP_l'(z)\big),
 \qquad z=u_i\cdot u_j,\quad
 s=\alpha_i,\quad t=\alpha_j,\quad p=s+t,\quad U_*=st .
 \tag{7}
$$
We have $p\le L\le n-1$.

Under that monomial times the active indicator and product sphere measure in $E$, the pair variable $z$ has density up to a positive constant
$$
 w_n(z)(1-z^2)R(z),\qquad
 w_n(z)=(1-z^2)^{(n-3)/2},\qquad
 R(z)=\int_0^\infty\frac{x^s\,dx}{(1+2zx+x^2)^{(p+2)/2}} .
 \tag{8}
$$

Here are details. Fix $u=u_i,v=u_j$, writing $z=\cos\theta$, $0<\theta<\pi$. Let the other $d-1$ independent sphere points be $W$, spanning a hyperplane in $E$ with random choice of unit normal $e$. Almost surely every $d$ rows are independent. Averaging the signs of the rows of $W$ gives zero active choices unless $e\cdot u,e\cdot v$ have opposite signs; in that case exactly one sign pattern works, by solving for the unique dependence. Absolute minors do not change. By choosing the sign of $e$ we can therefore impose $e\cdot u>0>e\cdot v$ up to constant factor. The minors $a_i,a_j$ are the parallelotope volume of $W$ times $|e\cdot v|,|e\cdot u|$ respectively. Each remaining minor, obtained by deleting one row of $W$, is the absolute determinant in $e^\perp\cap E$ of the remaining rows of $W$ there together with
$$
 q=(e\cdot u)v-(e\cdot v)u .
$$
Conditional on $e$, the distribution of $W$ before imposing signs is invariant under orthogonal transformations of this hyperplane. Integration thus contributes, apart from a positive constant, the factor $|q|^{L-p}$ in addition to $|e\cdot v|^s|e\cdot u|^t$. This also applies for $d=2$.

The projection of $e$ onto the pair plane has uniform azimuth $\phi$ from $u$ toward $v$, independent of its length $r$, and $|q|=r\sin\theta$. Integrating out $r$, and including the ordinary pair density, leaves
$$
 (\sin\theta)^{d-3+L-p}
 \int_{\cos\phi>0>\cos(\phi-\theta)}
 (\cos\phi)^t(-\cos(\phi-\theta))^s\,d\phi
$$
with the integral over one period. Use $x=-\cos(\phi-\theta)/\cos\phi$, ranging once over $(0,\infty)$, with
$$
 \cos\phi=\frac{\sin\theta}{\sqrt{1+2zx+x^2}},\qquad
 |d\phi|=\frac{\sin\theta\,dx}{1+2zx+x^2}.
$$
This proves (8).

## 5. The spectral comparison

Let $C_l$ be the integral of (7) against the unnormalized density displayed in (8). We prove
$$
 C_l\le C_2\quad(l\ge3),\qquad
 \inf_{l\ge3}(C_2-C_l)>0\quad\text{if }s\ge2\text{ or }t\ge2 .
 \tag{9}
$$
The kernel $R$ satisfies
$$
 (1-z^2)R''-(p+3)zR'-(s+1)(t+1)R=0.
 \tag{10}
$$
Indeed $x=\exp u$ gives the integral of $2^{-a}e^{b u}(z+\cosh u)^{-a}$ with $a=(p+2)/2,\ b=(s-t)/2$. On the factor $(z+\cosh u)^{-a}$ the operator $\partial_u^2$ acts as $a^2+(2a+1)z\partial_z+(z^2-1)\partial_z^2$. Integrate twice by parts using $a>|b|$. The kernel is smooth at $z=1$; near $-1$,
$$
 R^{(j)}(z)=O\big((1+z)^{-(p+1)/2-j}\big)
$$
by comparing $z+\cosh u$ with $1+z+u^2$ on $[-1,1]$ and using exponential decay outside. The sign of $R^{(j)}$ is $(-1)^j$.

Put
$$
 W=(1-z^2)^{(n-3)/2+l},\quad c_{n,l}=2^l((n-1)/2)_l,\quad
 J_l=\frac{1}{c_{n,l}}\int_{-1}^1 W R^{(l-2)},\qquad l\ge2 ,
$$
where the subscript on parentheses denotes rising factorial. We claim
$$
 C_l=\frac{J_l}{n-p}\big(A\tau_l+D_0\big),\qquad
 A=s(s-1)+t(t-1),\quad D_0=U_*\big((n+1)p-2n-2U_*\big).
 \tag{11}
$$
To verify, write $H=R^{(l-2)}$, $M_l=(s+l-1)(t+l-1)$. Differentiating (10) gives
$$
 (1-z^2)H''-(p+2l-1)zH'-M_l H=0,\qquad
 \int W zH'=\frac{M_l}{n-p}\int WH,
 \tag{12}
$$
the second by integration against $W$. For $Q=(1-z^2)R$,
$$
 Q^{(l)}=(p-1)zH'+\big(U_*+(p-1)(l-1)\big)H.
$$
Rodrigues' formula $w_nP_l=(-1)^l W^{(l)}/c_{n,l}$ and (12) imply
$$
 \int w_n Q P_l=J_l\,\frac{(n-1)U_*+(p-1)\tau_l}{n-p}.
 \tag{13}
$$
The zonal equation gives
$$
 (n-1)(P_l-zP_l')=-\tau_l P_l-(1-z^2)P_l'',\qquad
 P_l''=\frac{\Lambda_l\tau_l}{(n-1)(n+1)}P_{l-2}^{[n+4]},
$$
where the last polynomial uses ambient dimension $n+4$ (differentiate the equation twice and normalize at one). Since $w_n Q(1-z^2)=w_{n+4}R$ and $c_{n,l}/c_{n+4,l-2}=(n-1)(n+1)$, Rodrigues gives
$$
 \int w_n Q(1-z^2)P_l''=\Lambda_l\tau_l J_l .
$$
Substitution gives (11). Boundary terms vanish: for instance $Q^{(j)}W^{(l-1-j)}=O((1+z)^{(n-p)/2})$ at $-1$ and the powers at $1$ are positive for $0\le j<l$. In (12) the term $W(1-z^2)H'$ has the same or better bound, as do the analogous boundary terms in dimension $n+4$.

For the ratio of the integrals, put $T=n+2l$ and denote normalized averaging against $WH$ (of constant sign) by brackets. Integrating by parts, and also applying (12)'s equation against $W(1-z^2)$, gives
$$
 \frac{\int W(1-z^2)zH'}{\int WH}
 =T\langle z^2\rangle-1
 =\frac{M_l}{n-p+2}(1-\langle z^2\rangle).
$$
One integration by parts in $\int W(1-z^2)^2 H''$ multiplies the numerator on the left by $T+1$. As $c_{n,l+2}/c_{n,l}=T^2-1$, this yields
$$
 \frac{J_{l+2}}{J_l}=\frac{M_l}{M_l+T(n-p+2)} .
$$

Both $A,D_0$ are nonnegative and both vanish if $A=0$: for $U_*>0$ use $p\ge2$, $n\ge p+1$ and $U_*\le p^2/4$. When $A>0$, $C_l$ has sign $(-1)^l$ and $|C_{l+2}|<|C_l|$. Indeed $\tau_{l+2}-\tau_l=2T$ and the comparison reduces, with $q=l-1$, to
$$
 \begin{aligned}
 &(n-p+2)(A\tau_l+D_0)-2A M_l\\
 &\qquad=(n-p)\big[A q(q+n+2)+U_*\big((n+3)p-2n-4-2U_*\big)\big]>0 .
 \end{aligned}
$$
For the last bracket involving $U_*$, the same bounds with $p\ge2$ suffice when $U_*>0$. Thus (9) follows, the even terms for $l\ge4$ being bounded by $C_4<C_2$ when $A>0$.

Each pair integral has a positive coefficient independent of degree in the expansion of the subtracted terms in (6). Therefore $H_{k,l}\ge H_{k,2}$, with a uniform strict gap for $k=3$, since then $L=n-1\ge2$ and we can use $s=L,t=0$. The $H_{k,l}$ are also bounded independently of $l$ by (11) and the ratio estimate. The degree zero and one modes, like degree two, are null by affine invariance. Consequently the Hessian extends to a bounded bilinear form $\mathcal H$ on $H^1$, and
$$
 \mathcal H(f,f)\ge c\|f\|_{H^1}^2\quad
 \text{for } f\perp\{\text{degrees }0,1,2\}.
 \tag{14}
$$
Indeed the eigenvalue on degree $l\ge3$ is $N\tau_l\sum_k\pi_k H_{k,l}$ by (5)–(6), comparable to $1+\Lambda_l$. The spectral computation first applies to finite sums; smooth harmonic expansions converge in $C^2$ for smooth data, giving the stated extension by density.

## 6. Rough perturbations: preliminary estimates

It suffices to prove (1) for smooth positive-curvature bodies with constants independent of derivatives. Indeed arbitrary convex bodies can be approximated by these (smooth support functions by rotation averaging and add a small ball), then renormalized. Radial functions of bodies converging in a fixed annulus converge in $H^1$: they are reciprocals of polar support functions, whose gradients are uniformly bounded and converge almost everywhere by convexity and uniform convergence (at points of differentiability use uniqueness of the support point of the limit). Volumes and difference-body volumes are continuous. Halve the neighborhood radius for passage to limits.

If (1) fails for the smooth class there are normalized $K\to B$ with $g=\rho_K-1$ not identically zero and, on writing $\epsilon=\|g\|_{H^1}$,
$$
 \limsup\frac{G(K)-1}{\epsilon^2}\le0 .
 \tag{15}
$$
We suppress sequence indices. Then $\|g\|_\infty+\|\nabla g\|_\infty=o(1)$, and $\nabla^2 g\le C I$. Indeed $1/(1+g)=h_{K^\circ}$ tends to one uniformly; its squared value plus squared gradient length is the squared length of a support point, uniformly tending to one. Its spherical Hessian is bounded below by $-h_{K^\circ}I$. The claims follow by reciprocation. Moreover
$$
 \|\operatorname{proj}_{\{0,1,2\}}g\|_{H^1}=O(\epsilon^2)
 \tag{16}
$$
by expanding the zero centroid and trace-free inertia integrals with densities $(1+g)^{n+1}$ and $(1+g)^{n+2}$, since the remainder integrates to $O(\int g^2)$ and the mean is zero. Along a subsequence
$$
 g/\epsilon \rightharpoonup f\text{ in } H^1,\qquad
 g/\epsilon\to f\text{ in } L^2.
$$
Here we used compact Sobolev embedding on the sphere, and $f$ has no degrees zero through two.

We give two estimates used below.

* For any smooth $r$ with $\nabla^2 r\le C I$, put $M_r=M(|\nabla r|)$, where $M$ is the spherical Hardy–Littlewood maximal operator on geodesic balls. For small $R>0$,
$$
 \sup_{B(u,R)}|\nabla r|\le C'(R+M_r(u)),\qquad
 \|M_r\|_2\le C'\|\nabla r\|_2 .
 \tag{17}
$$
The second estimate is the usual maximal theorem. For the first, if the gradient at $v$ in the ball has length greater than $4(C+1)R$, its derivatives in directions with cosine at least $1/2$ to the negative gradient remain negative of magnitude at least a quarter of its length over geodesic distance $R$. That sector is a fixed fraction in measure of $B(u,2R)$, proving the bound.

* For each label set, (2) at the ball gives
$$
 \mathbb E_B\Delta^{-2}<\infty,
 \tag{18}
$$
where expectations use normalized cone measure (or condition on the given label set). For $d<n$ the factor $\Delta^{n-d+1}$ suffices. For $d=n$ we must integrate $\Delta^{-1}$ on the active domain against independent sphere points. There $\Delta$ dominates the larger of the two absolute minors on the first $n-1$ rows together with either last row. This maximum is the product of the first $n-1$ Gram–Schmidt distances to previous spans and the larger of two final distances to their common span. After this bound discard the active condition. Each of the first $n-1$ distances conditionally has probability $O(t^2)$ of being below $t<1/2$ by codimension at least two, and the last maximum also does by independent codimension-one draws. These follow by spherical coordinates and give bounded inverse first moments by successive integration.

## 7. Comparing with a smooth weak-limit approximation

Fix any smooth $f_0$ with $\|f_0\|_{H^1}\le2$. Use as reference $K_0$ of radial function $\rho_0=1+\epsilon f_0$ and put
$$
 r=g-\epsilon f_0,\quad \|r\|_{H^1}\le3\epsilon .
$$
The reference converges smoothly to $B$, so is strictly convex of positive curvature eventually. In estimates below absolute constants are independent of $f_0$ once the sequence is far enough for that fixed $f_0$. In particular $r$ has uniformly bounded Hessian from above and is small in $C^1$.

Let $Y$ have normalized cone measure $\zeta_{K_0}/F(K_0)$. Write
$$
 R_K(Y)=\max\{s:sY\in D_m K\}.
$$
Then $F(K)/F(K_0)=\mathbb E_0 R_K^N$, where $\mathbb E_0$ denotes reference expectation. On each chart of $K_0$ use its data from §2 and solve
$$
 t h_i+u_i\cdot z=c_i r(v_i),\qquad z\in E .
 \tag{19}
$$
The determinant is $\Delta a$ with $a$ close to one. Thus $|t|\le C\|r\|_\infty$, $|z|\le C\Delta^{-1}\sum_i|r(v_i)|$. We have
$$
 \mathbb E_0(t^2+|z|^2)\le C\|r\|_2^2,\qquad
 \mathbb E_0\sum_i M_r(v_i)^2\le C\|\nabla r\|_2^2 .
 \tag{20}
$$
Indeed after inactive integration the density (2) is bounded by a constant times the ball density. In the latter law average over a common rotation with $\Delta$ fixed, so each $u_i$ has uniform marginal. The map $u\mapsto\widehat p(u)$ is a diffeomorphism smoothly close to identity. Use (17)–(18).

We claim
$$
 \mathbb E_0 R_K\ge 1+\mathbb E_0 t-C\epsilon\|r\|_2 .
 \tag{21}
$$
For $|z|$ larger than a small fixed threshold use the trivial $R_K\ge1+t-C|z|^2$. Otherwise try scale $1+t$ with common shift $z$. With
$$
 \phi_0(x)=|x|-\rho_0(\widehat x),\qquad
 \phi(x)=\phi_0(x)-r(\widehat x),
$$
the condition for membership in $K$ at nonzero $x$ is $\phi(x)\le0$. We have $\nabla\phi_0(p_i)=u_i/c_i$ since the gradient is normal with radial derivative one. The Hessian of $\phi_0$ in a fixed annulus around the sphere is bounded. For the active points Taylor's inequality, (17) and (19) give, with $q=|t|+|z|$,
$$
 \phi((1+t)p_i+z)
 \le C(q^2+q M_r(v_i)).
 \tag{22}
$$
In fact the linear term of $\phi_0$ is exactly $r(v_i)$, and the direction changes by at most $Cq$. Decreasing scale from $1+t$ while staying in $[3/4,5/4]$ reduces the left side at rate at least $1/2$ for $|z|$ small, because $K$ tends to $B$ in radial $C^1$.

Inactive points are independent uniform in $K_0$. Write them $p_j=a_j\rho_0(b_j)b_j$ with $b_j$ unit and $0\le a_j\le1$. Their directions have bounded density and given directions the $a_j$ have density $n a_j^{n-1}$. Points with $a_j<1/2$ already fit throughout the trial range for small $|z|$. For $a_j\ge1/2$,
$$
 \phi((1+t)p_j+z)\le -\tfrac12(1-a_j)+H_j,\qquad H_j=C(q+|r(b_j)|),
$$
by the uniform Lipschitz bounds on that annulus. Decreasing scale reduces the left side at rate at least $1/4$. Thus it suffices to subtract from $1+t$ the sum of twice the error bounds in (22) and
$$
 4\sum_{j\notin I} H_j\,1_{\{1-a_j\le 2H_j\}}.
 \tag{23}
$$
For sufficiently small fixed threshold on $|z|$ and large sequence index the total adjustment stays within the trial range, since $\|M_r\|_\infty=o(1)$. Its expectation is at most $C\epsilon\|r\|_2$ by (20) and Cauchy–Schwarz; for (23) first condition on active data and inactive directions to get a bound by $C\sum \mathbb E_0 H_j^2$. This proves (21).

By $s^N\ge1+N(s-1)$ for $s\ge0$, (3)–(4), and (21), we obtain
$$
 G(K)\ge G(K_0)+G'_{K_0}[r]-C\epsilon\|r\|_2 ,
 \tag{24}
$$
using radial derivatives here. Indeed for the numerator the linear term is $F(K_0)N\mathbb E_0t$. The denominator factor $|K|^{-m}$ has Taylor error $O(\|r\|_2^2)$ by radial integration and both first variations are $O(\|r\|_2)$.

For fixed $f_0$ the density of the radial first variation of $G$ with respect to sphere measure is smooth in $\epsilon$ at $K_0$, with bounded first two parameter derivatives (constants here can depend on $f_0$). To verify this for (3), integrate out inactive points, disintegrate each active summand under the ball chart law conditional on its $u_i$, and change variable $u_i\mapsto v_i$ as in (4). The conditional law is obtained by rotating a fixed law in local smooth orthogonal frames. Rotations leave $\Delta,\lambda_i$ unchanged, and all additional weights in (2)–(4), together with the change-of-variables Jacobian, have bounded derivatives of each fixed order because $K_0$ converges smoothly to $B$ and $a$ stays bounded below. Hence differentiation under the integral is valid. The zero-order term vanishes by stationarity, and the linear term tested against any smooth function is given by $\mathcal H(f_0,\cdot)$. Consequently
$$
 G'_{K_0}[r]=\epsilon\mathcal H(f_0,r)+O_{f_0}(\epsilon^2\|r\|_2).
$$
Taylor expand $G(K_0)$ itself to second order along the fixed smooth path, divide (24) by $\epsilon^2$ after subtracting one, and use weak convergence in $H^1$ and strong convergence in $L^2$. In view of (15),
$$
 0\ge \tfrac12\mathcal H(f_0,f_0)+\mathcal H(f_0,f-f_0)-C\|f-f_0\|_2 .
$$
Approximate $f$ strongly in $H^1$ by such smooth $f_0$. By (14) and (16) we have $f=0$. In particular
$$
 \|g\|_2=o(\epsilon),\qquad \|\nabla g\|_2=(1+o(1))\epsilon .
 \tag{25}
$$

## 8. A transverse gain when the $L^2$ part vanishes

Work under (25), now using $K_0=B$. Denote its normalized cone expectation by $\mathbb E$. The unshifted-in-$E^\perp$ construction of §7 with $r=g$ gives
$$
 R_K(Y)\ge 1+t-L_0,\qquad
 t=\sum_i\lambda_i g(u_i),\quad \mathbb E t=0,\quad L_0\ge0,\quad
 \mathbb E L_0=o(\epsilon^2).
 \tag{26}
$$
The mean of $t$ is zero by rotational invariance. We improve (26) on part of a single positive-mass chart of size three. All parameters chosen below are fixed before sending $\epsilon\to0$.

### 8.1. A controlled target shift

Choose a sufficiently small $\eta>0$. On the sphere define
$$
 T(v)=\widehat{v-\eta\nabla g(v)},\qquad
 W(u)=\frac{v}{u\cdot v}-u\in u^\perp,\quad v=T^{-1}(u).
$$
This inverse exists. Indeed the differential before normalization sends a tangent vector $\xi$ to
$$
 (I-\eta\nabla^2g)\xi+\eta(\nabla g\cdot\xi)v.
$$
The tangential part has length at least $(1-C\eta)|\xi|$. Orthogonal projection to $T(v)^\perp$ retains at least $(v\cdot T(v))$ times its length, up to the subtraction of the small normal component. Since $\|\nabla g\|_\infty=o(1)$, normalization thus leaves every singular value at least $1/2$. The map is a local diffeomorphism of a compact connected sphere, and the homotopy obtained by decreasing $\eta$ to zero gives degree one (equivalently use the covering property and simple connectivity). It is a diffeomorphism.

We have $\widehat{u+W}=v$, $|W|=\eta|\nabla g(v)|$, $\|W\|_\infty=o(1)$ and
$$
 c\eta\epsilon\le\|W\|_2\le C\eta\epsilon,\qquad
 g(\widehat{u+W})-g(u)\ge c|W|^2/\eta .
 \tag{27}
$$
Constants are independent of small $\eta$. The lower norm bound uses the Jacobian lower bound for $T$ and (25). For the upper bound use (17) with center $u$ and radius $2|W|$ to get $|W|\le C\eta(|W|+M_g(u))$ and absorb. For the pointwise gain, the geodesic from $v$ to $u$ has length $\arctan |W|$ in the direction of $-\nabla g(v)$ when $W\ne0$. Use the upper bound on $\nabla^2g$ in Taylor's inequality from $v$.

### 8.2. The triangle and its trial scale

Fix one label set with three active points. In this chart write
$$
 u=u_1,\quad E=\operatorname{span}(u,e),\qquad
 u_j=\cos\theta_j\,u+\sin\theta_j\,e,\quad j=2,3 .
$$
Conditionally on the chart, $u$ is uniform and $e$ uniform on the unit sphere of $u^\perp$; the angles have joint density proportional to $\Delta^{n-1}$ on the active domain, independent of the frame. This follows from (2) by using a random choice of orientation of $E$ after specifying $u$. All expectations can include this auxiliary choice. Use a fixed nonzero smooth weight $0\le\psi\le1$ supported in a small neighborhood of $(2\pi/3,4\pi/3)$ within this angle domain, with $\Delta,\lambda_i$ bounded below by positive constants. Only angles on this specified oriented patch receive weight; there is no need to use both orientations.

On this patch use a common extra shift
$$
 w=P W(u)=W(u)-(e\cdot W(u))e\ \in E^\perp.
$$
Solve in $t_1\in\mathbb R,\ z_1\in E$
$$
 t_1+u_i\cdot z_1=g(\widehat{u_i+w}),\qquad 1\le i\le3 .
$$
Then
$$
 t_1-t=\sum_i\lambda_i\left[g(\widehat{u_i+w})-g(u_i)\right],\qquad
 \mathbb E_{\rm patch} (|t_1|+|z_1|)^2=o(\epsilon^2)
 \tag{28}
$$
where patch expectations mean integration restricted to this patch. Indeed $\Delta$ is bounded below and the right sides of the system differ from $g(u_i)$ by at most $C\|\nabla g\|_\infty |W(u)|$. Apply (25),(27) and uniform spherical marginals. Also $q_1=|t_1|+|z_1|=o(1)$ uniformly there.

The trial points $(1+t_1)p_i+z_1+w$ give
$$
 R_K(Y)\ge 1+t_1-L_1,\qquad L_1\ge0,\qquad
 \mathbb E_{\rm patch} L_1\le C\eta^2\epsilon^2+o(\epsilon^2)
 \tag{29}
$$
with $C$ independent of $\eta$. To check this, at active points $p_i=u_i$ the length has linear term $t_1+u_i\cdot z_1$ since $w\perp E$. The direction differs from $\widehat{u_i+w}$ by $O(q_1)$. By (17) around $u_i$, the violation of membership is at most
$$
 C\left[|w|^2+q_1^2+q_1(|w|+M_g(u_i))\right].
$$
The expectation has the bound of (29) by (27),(28). Inactive labels cost at most $C\mathbb E_{\rm patch}(q_1^2+|w|^2+ \|g\|_2^2)$ as in (23), now with $H_j=C(q_1+|w|+|g(b_j)|)$. The same scale reduction works since all shifts tend uniformly to zero.

### 8.3. Integrated gain and cancellation

Fix a small $\delta>0$ independent of $\eta$, and take a smooth $0\le\chi\le1$ supported in $(-1,1)$ and equal to one on $[-1/2,1/2]$. Put
$$
 \omega=\psi(\theta_2,\theta_3)
 \chi\left(\frac{e\cdot W(u)}{\delta|W(u)|}\right)
$$
on this chart, zero elsewhere or when $W=0$. Conditional on $u$ with $W\ne0$, the average over $e$ of the $\chi$ factor is between $c\delta$ and $C\delta$ since $n\ge3$. On its support $|w-W|\le\delta|W|$. By (17) and (27),
$$
 g(\widehat{u+w})-g(u)
 \ge c|W|^2/\eta - C\delta |W|(|W|+M_g(u)).
$$
Consequently the first contact contributes
$$
 \mathbb E\,\omega\lambda_1\left[g(\widehat{u+w})-g(u)\right]
 \ \ge\ c\delta\eta\epsilon^2-C\delta^2\eta\epsilon^2 .
 \tag{30}
$$
Here one first integrates in $e$ and the angles, using the fixed positive mass of the chart and the weighted patch, then uses (27) and Cauchy–Schwarz. Constants are independent of small $\delta,\eta$.

For either other contact $j$, we claim
$$
 \left|\mathbb E\,\omega\lambda_j
 \left[g(\widehat{u_j+w})-g(u_j)\right]\right|
 \le C_\delta \|g\|_2\,\mathbb E |W(u)|=o(\epsilon^2),
 \tag{31}
$$
where the expectation on the right denotes uniform $u$. Fix $u$ with $W\ne0$ and integrate out the other angle. As $e,\theta_j$ vary, $v'=u_j$ has a smooth weighted density on the sphere supported away from both poles $\pm u$. In fact on each of the two specified angle intervals $\sin\theta_j$ has fixed sign and is bounded away from zero. Thus the polar change of variables is smooth with bounded Jacobian factors, and $e$ is the normalized projection of $v'$ to $u^\perp$ with the corresponding sign. The resulting density, including $\lambda_j$, the angular determinant, $\psi$ and $\chi$, has $C^1$ norm bounded by $C_\delta$, uniformly in $u,W$. No derivatives of $W$ are taken. On this support $w=W-(e\cdot W)e$ is a smooth function of $v'$ with $C^1$ norm at most $C|W|$, and it may be extended by a smooth cutoff away from the poles preserving the bound. Thus $v'\mapsto\widehat{v'+w(v')}$ is a diffeomorphism $C^1$-close to the identity by $O(|W|)$ (local invertibility and degree one). The weighted density after this change differs from the original in sup norm by at most $C_\delta|W|$ by the Jacobian formula. Integration against $g$ and then over $u$ proves (31).

Take the convex combination of (26) and (29) with weight $\omega$ for (29). By (28),(30),(31),
$$
 \mathbb E R_K\ge
 1+(c\delta\eta-C\delta^2\eta-C\eta^2)\epsilon^2-o(\epsilon^2).
$$
Choose $\delta$ small first and then $\eta$ small enough that the coefficient is positive. By (25) and $\int g=0$ the denominator $|K|^m/|B|^m=1+o(\epsilon^2)$. Radial integration and $s^N\ge1+N(s-1)$ now contradict (15). This completes the proof of (1).
