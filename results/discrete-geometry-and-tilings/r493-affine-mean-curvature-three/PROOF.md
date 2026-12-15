# Nonnegative affine mean curvature characterizes maximality in three-space

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r493.md). This is not peer review or formal verification.

Research manuscript, 14 December 2026. A complete argument is given for ambient dimension three; it has not been independently refereed. See [source and scope notes](../../../review/reports/r493.md#5-prior-work).

**Question and convention.** Sheng, Trudinger and Wang, [*Enclosed convex hypersurfaces with maximal affine area*, Math. Z. 252 (2006), 497–510](https://doi.org/10.1007/s00209-005-0862-1), ask in [final Remark (3), manuscript p. 15](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=15) whether a uniformly convex boundary of everywhere nonnegative affine mean curvature coincides with the maximizing hypersurface. We answer **yes in ambient dimension three**, their $n=2$, the setting of their Theorem 1.1. We consider a bounded convex domain $U$ with $C^4$ uniformly convex boundary, hence positive principal curvatures, and take $K=\overline U$. Enclosed competitors may touch the boundary, as in the contact-set formulation after (1.3) of that paper. If competitors are required to lie strictly in $U$, the supremum is the same by interior homotheties, but in the affirmative case it is not attained by any such competitor.

For a convex body $C$ write $h_C$ for its support function, $S_C$ for its surface area measure on $\mathbb S^2$, and
$$
 \Omega(C)=\int_{\partial C}\kappa_C(x)^{1/4}\,d\mathcal H^2(x)
          =\int_{\mathbb S^2} f_C^{3/4}\,du
$$
for its ordinary affine area, using generalized curvature and the density $f_C$ of the absolutely continuous part of $S_C$ with respect to spherical area $du$. There is no center restriction. We regard affine mean curvature $H_A$ on $\partial K$ as a function of the outer normal; our sign and normalization give $H_A=2$ on the unit sphere.

**Theorem.** The following conditions are equivalent:
1. $H_A\ge0$ everywhere on $\partial K$.
2. $\Omega(L)\le\Omega(K)$ for every convex body $L\subseteq K$.

If they hold, the maximizer is unique. Indeed, for every $L\subseteq K$ and every unit vector $e$, writing $r=w_L(e)/w_K(e)$ for the ratio of widths,
$$
 \frac{\Omega(L)}{\Omega(K)}\ \le\ \frac{\sqrt r(3-r)}2,\qquad
 1-\frac{\Omega(L)}{\Omega(K)}
 \ \ge\ \frac38\left(\frac{d_H(K,L)}{\operatorname{diam}K}\right)^2 .
 \tag{1}
$$
Moreover, without any inclusion assumption on the convex body $L$, if $H_A\ge0$ then
$$
 \boxed{\quad
 \frac12\int_{\mathbb S^2} h_L H_A\,dS_K
 \ \ge\ \Omega(K)^{1/3}\Omega(L)^{2/3},\quad}
 \tag{2}
$$
with equality exactly for positive homothets of $K$, up to translation.

We give the proof including the matched-section inequality from the [earlier three-dimensional uniqueness draft, §2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/427ad6c2eb2c544fc1dd1e6f3753d80aa2b0f319/research/lattice-affine-area/UNIQUENESS-3D.md). This uses neither its uniqueness conclusion nor any general-body regularity theorem. The new step is to evaluate a one-sided derivative of a support-function envelope, using mixed area measures instead of differentiating the sections at the poles.

## 1. First variation and a one-sided bound

On $\mathbb S^2$ put $A_b=\nabla^2_{\mathbb S}b+bI$, $H=A_{h_K}$, $f=f_K=\det H$ and $q=f^{-1/4}$. Here $h_K$ is $C^4$ by inverse Gauss parametrization, $H$ is positive definite and $q$ is $C^2$. Every $C^2$ function $b$ on the sphere is a difference of support functions: $b+c$ is one for $c$ sufficiently large because $A_b+cI>0$. This criterion follows from the Hessian of the one-homogeneous extension, which has tangent block $A_b$ and zero radial row and column at unit vectors.

Use the mixed area measure $S(B,C)$, normalized by $S(C,C)=S_C$ and
$$
 \int h_D\,dS(B,C)=3V(D,B,C),
$$
where $V$ is symmetric mixed volume with $V(C,C,C)=|C|$. Extend by differences to support-function differences in any argument; thus $S(q,C)$ is a finite signed measure, weakly continuous in $C$. The density of $2S(q,K)$ is $f\,\operatorname{tr}(H^{-1}A_q)$ by comparing terms linear in $t$ in the area measure for support function $h_K+tq$ and in $\det(H+tA_q)$.

For a smooth test function $\varphi$, the functions $h_K+t\varphi$ are support functions of uniformly convex bodies $K_t$ for small $|t|$. Differentiating the determinant formula and using mixed-volume symmetry, with $p=3/4$, gives
$$
 \frac{d}{dt}\Omega(K_t)\big|_{t=0}
 =2p\int q\,dS(\varphi,K)
 =2p\int\varphi\,dS(q,K)
 =p\int\varphi\,\operatorname{tr}(H^{-1}A_q)\,dS_K.
 \tag{3}
$$
In particular translation and scaling, using the same formula for $C^2$ tests, give respectively zero derivative and $\tfrac32\Omega(K)$.

**Sign check.** In the convention of [Sheng–Trudinger–Wang, p. 2](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=2), a locally convex lower graph $x_3=g(x_1,x_2)$ has
$$
 H_A=-\tfrac13\partial_{ij}(wU^{ij}),\qquad
 w=(\det D^2g)^{-3/4},\qquad U=\operatorname{cof}D^2g
$$
with summation over $i,j$. For $\varphi$ supported in the interior of a normal chart of this graph, the variation of graph height at fixed horizontal position is $\dot g=-\sqrt{1+|\nabla g|^2}\,\varphi(\nu)$: the normal component of boundary velocity is $\varphi(\nu)$ and the outer normal points down. The variation vanishes near the edge of a slightly larger chart, since the support perturbation vanishes there. Differentiating the graph formula $\int(\det D^2g)^{1/4}dx$ and integrating by parts twice gives
$$
 \tfrac14\int wU^{ij}\partial_{ij}\dot g\,dx
 =-\tfrac34\int H_A\dot g\,dx
 =p\int H_A\varphi\,dS_K.
$$
Such charts cover the boundary after rigid motions. Comparison with (3) therefore yields
$$
 H_A=\operatorname{tr}(H^{-1}A_q),\qquad 2S(q,K)=H_A S_K. \tag{4}
$$
In particular, if $H_A<0$ somewhere, a smooth nonpositive test supported there and not identically zero produces enclosed bodies of strictly larger affine area for small $t>0$. This proves necessity.

For an arbitrary path $C_t$ of convex bodies, $t\downarrow0$, suppose
$$
 (h_{C_t}-h_K)/t\ \longrightarrow\ \psi
 \quad\text{uniformly on }\mathbb S^2.
$$
Concavity of $x^p$, positivity of $q$ and nonnegativity of the singular part of $S_{C_t}$ give
$$
 \Omega(C_t)-\Omega(K)
 \le p\int q\,d(S_{C_t}-S_K)
 =p\int(h_{C_t}-h_K)\,d\big(S(q,C_t)+S(q,K)\big).
$$
Here we expanded the two repeated slots and used symmetry. The signed measures in parentheses converge weakly to $2S(q,K)$ with uniformly bounded total variation: express $q$ as a fixed difference and use weak continuity of mixed area measures. Thus
$$
 \limsup_{t\downarrow0}\frac{\Omega(C_t)-\Omega(K)}t
 \le p\int \psi H_A\,dS_K . \tag{5}
$$
This bound requires no smoothness of $C_t$.

We use the standard mixed-volume and area-measure facts in [Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Ch. 5](https://www.cambridge.org/core/books/convex-bodies-the-brunnminkowski-theory/400F6173EE613859F144E9598DDD8BDF), and the generalized support and boundary representations of affine area, e.g. [Zhao, §1 and §2](https://arxiv.org/pdf/1509.05485#page=2), [Schneider, (3) and (5)](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf#page=5).

## 2. Matched sections

For a unit vector $e$ let $a_C=\min_{x\in C}e\cdot x$, $W_C=w_C(e)$ and $s_C(x)=(e\cdot x-a_C)/W_C$. For bodies $C_0,C_1$ and $0\le t\le1$ define
$$
 M_t=\{(1-t)x_0+t x_1:\ x_i\in C_i,\ s_{C_0}(x_0)=s_{C_1}(x_1)\}.
$$
This is a compact convex body, as a linear image of the compact convex set of matching pairs, with nonempty interior by taking full-dimensional relative sections at interior heights. Write $W_t=(1-t)W_{C_0}+t W_{C_1}=W_{M_t}$. We claim
$$
 \frac{\Omega(M_t)}{\sqrt{W_t}}
 \ \ge\ (1-t)\frac{\Omega(C_0)}{\sqrt{W_{C_0}}}
       +t\frac{\Omega(C_1)}{\sqrt{W_{C_1}}}.
 \tag{6}
$$
First suppose both inputs are smooth and positively curved. Use $e$ as vertical axis. At relative height $s\in(0,1)$ let $b(s,\theta)$ be the support function of the horizontal section of $C$ in planar direction $u=(\cos\theta,\sin\theta)$, and put $D=b+b_{\theta\theta}$, $W=W_C$. The section is transverse with positive curvature, so $D>0$ and the section parametrization is smooth: away from the poles the projected normal is nonzero and the normal angle varies with positive derivative in section arclength. In the parameters $(\theta,s)$ the boundary point and outer normal are
$$
 X=(b u+b_\theta u',\,a_C+sW),\qquad
 \nu=(W u,-b_s)/\sqrt{W^2+b_s^2}.
$$
Since $X_\theta=(D u',0)$ and $X_s=(b_s u+b_{s\theta}u',W)$, the area element is $D\sqrt{W^2+b_s^2}\,d\theta\,ds$, and $-\nu\cdot X_{ij}$ has diagonal entries $WD/\sqrt{W^2+b_s^2}$ and $-W b_{ss}/\sqrt{W^2+b_s^2}$, with zero cross term. Taking the determinant ratio gives
$$
 \kappa=\frac{W^2(-b_{ss})}{D(W^2+b_s^2)^2},\qquad
 \frac{\Omega(C)}{\sqrt W}
 =\int_0^1\!\!\int_0^{2\pi}D^{3/4}(-b_{ss})^{1/4}\,d\theta\,ds.
$$
Both $D$ and $-b_{ss}$ are positive and interpolate linearly under the matched operation, since its section support is $(1-t)b_0+t b_1$. Thus the same parametrization applies on the whole open height interval of $M_t$ and its two extreme sections are singletons, of zero surface area. Concavity of $(x,y)\mapsto x^{3/4}y^{1/4}$ proves (6) for these inputs.

To pass to arbitrary bodies use upper semicontinuity of affine area, as in [Sheng–Trudinger–Wang, (1.2)–(1.3)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=2), and smooth approximants converging also in affine area. For completeness, take a random $3\times3$ matrix $B$ with radial smooth compactly supported probability density in its nine entries and set
$$
 h_\epsilon(x)=\mathbb E\,h_C((I+\epsilon B)x)+\epsilon |x|.
$$
It is sublinear and converges uniformly to $h_C$ on the sphere. The first term equals $\int h_C(x+\epsilon |x| z)\rho(z)\,dz$ with $\rho$ the smooth compactly supported marginal density of the first column. It is smooth off zero, and the added ball makes the tangent Hessian positive definite. At every point $u$ of Alexandrov second-order expansion of $h_C$, its Euclidean Hessian after smoothing tends to the Alexandrov Hessian: for the Taylor polynomial this follows directly by the linear change $x\mapsto(I+\epsilon B)x$, and the remainder is uniformly $o(\epsilon^2)$ on the kernel support at $u$, while the second $x$-derivatives of the kernel
$$
 (\epsilon |x|)^{-3}\rho((y-x)/(\epsilon |x|))
$$
at $u$ have $L^1(dy)$ norm $O(\epsilon^{-2})$ by the chain rule. The added ball contributes $O(\epsilon)$. Such points have full spherical measure by homogeneity and Alexandrov's theorem. Since $f_C$ is almost everywhere the determinant of the tangent block of this Hessian, Fatou gives the lower limit inequality for affine areas, and upper semicontinuity the reverse.

The matched body is Hausdorff continuous in its two full-dimensional inputs for a fixed axis and $t$. Limits of matching pairs still match. Conversely at a common height $s\in(0,1)$, approximate both points in the converging bodies and adjust each relative height to $s$ by mixing with a top or bottom point with coefficient tending to zero. End pairs are limits of interior-height pairs by blending both entries toward any pair with common height $1/2$. These facts imply convergence by compactness. Applying upper semicontinuity to the left side for these approximants now proves (6).

## 3. The derivative of the matched path

Set $C_0=K$, $C_1=L$ and fix $e$. Let $x(v)$ denote the unique support point of $K$ in direction $v$. The support function of $M_t$ is the maximum, over the fixed compact set of matching pairs, of
$$
 v\cdot x_0+t\,v\cdot(x_1-x_0).
$$
Consequently the right derivative at zero is
$$
 \psi_e(v)=\max\{v\cdot y:y\in L,\ s_L(y)=s_K(x(v))\}-h_K(v)
 \ \le\ h_L(v)-h_K(v). \tag{7}
$$
Here is the uniform justification. The sections of a fixed convex body vary continuously in Hausdorff distance on the closed height interval: compactness gives upper limits and a point in a target section can be moved to any approaching height by blending with an appropriate extreme point, including at an endpoint by blending toward the opposite end. The support point of $K$ varies continuously, so $\psi_e$ is continuous. Taking $x_0=x(v)$ gives a lower bound $\psi_e(v)$ for the difference quotient. For any sequence $v_j\to v$, $t_j\downarrow0$, pass to a converging subsequence of maximizing pairs. Its first entry in the limit must maximize $v\cdot x_0$ over $K$, hence equal $x(v)$. The difference quotient is bounded above by $v_j\cdot(x_{1,j}-x_{0,j})$, whose limit is at most $\psi_e(v)$. This proves uniform convergence by compactness.

Assume $H_A\ge0$. With $r=W_L/W_K$, differentiating the explicit lower bound (6) at zero and applying (5), (7), gives
$$
 \frac{\Omega(L)}{\sqrt r}+\frac{r-3}{2}\Omega(K)
 \ \le\ p\int\psi_e H_A\,dS_K
 \ \le\ p\int(h_L-h_K)H_A\,dS_K . \tag{8}
$$
For $L\subseteq K$ the right side is nonpositive, giving the first bound in (1). For $0\le r\le1$ one has
$$
 1-\sqrt r(3-r)/2=(1-\sqrt r)^2(2+\sqrt r)/2
 \ge\tfrac38(1-r)^2.
$$
Choose $e$ maximizing the nonnegative support gap. Then $W_K-W_L\ge h_K(e)-h_L(e)=d_H(K,L)$, proving the second bound and uniqueness.

Finally, $p\int h_KH_A\,dS_K=\tfrac32\Omega(K)$ by scaling. Rearranging (8) gives
$$
 p\int h_LH_A\,dS_K
 \ \ge\ \Omega(L)/\sqrt r+r\Omega(K)/2
 \ \ge\ \tfrac32\Omega(K)^{1/3}\Omega(L)^{2/3}.
$$
The last inequality minimizes the middle expression over $r>0$. This proves (2). Equality is impossible if $\Omega(L)=0$. Otherwise equality requires $r=(\Omega(L)/\Omega(K))^{2/3}$ for **every** $e$, and equality in the last comparison of (8). By continuity, $\psi_e(v)=h_L(v)-h_K(v)$ wherever $H_A(v)>0$, for each $e$. This open set is nonempty by the scaling identity. Fix one such $v$ with a unique support point $y$ of $L$, possible by almost-everywhere differentiability of support functions. Formula (7) means that this very $y$ matches $x(v)$ for every axis. Hence
$$
 e\cdot(y-r x(v))=a_L-r a_K=h_L(e)-r h_K(e)
$$
for all $e$, using the common width ratio in the last equality. Thus $L=rK+y-r x(v)$. Conversely such homothets give equality by (3), (4), translation invariance and the homogeneity of $\Omega$.

**Dimensional scope.** This proof is specific to ambient dimension three. In ambient dimension $d$ the analogous section integrand is $\det(A_b)^{d/(d+1)}(-b_{ss})^{1/(d+1)}$ on $\mathbb S^{d-2}$, of degree $(d-1)^2/(d+1)>1$ when $d\ge4$. Joint concavity by the same argument fails. Neither the question in those dimensions nor arbitrary-container uniqueness there is resolved by this result.
