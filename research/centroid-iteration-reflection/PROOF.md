# Iterating the centroid body with a single reflection

Research draft, 13 December 2026. Proposed proof, not externally reviewed.

## Result

[Problem 15, AIM workshop on Mahler's conjecture and duality, 2010, p. 2](https://web.archive.org/web/20260928213022/https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=2) asks whether iterated centroid bodies approach the Euclidean ball in Banach–Mazur distance for $n\ge3$.

**Theorem.** Suppose a convex body $K\subset\mathbb R^n$, $n\ge2$, is invariant under a linear involution with a one-dimensional negative eigenspace and an $(n-1)$-dimensional fixed space. Then
$$
d_{\rm BM}(\Gamma^j K,B_2^n)\longrightarrow 1
$$
in the multiplicative convention. One reflection suffices; no smoothness, strict curvature or unconditionality assumption is needed. The same holds if any one iterate admits this symmetry.

This is a symmetry case of the question, not a result for all centrally symmetric bodies. A classification of fixed points up to dilation has been posted by [S. Chen](https://hexagonmath.org/2611.00335v1); the issue here is global convergence, not fixed points. The proof below does not use a fixed-point classification.

Use the unnormalized support function
$$
h_{\Gamma K}(u)=\int_K |u\cdot x|\,dx .
$$
Any positive scalar normalization gives the same conclusion since $\Gamma(TK)=|\det T|\,T\Gamma K$. After applying a change of coordinates and taking the first iterate, assume $K=-K$ and $K$ is invariant under $(x,y)\mapsto(-x,y)$ with $x\in\mathbb R$, $y\in\mathbb R^d$, $d=n-1$.

## 1. The squared half-chord

Write
$$
K=\{(x,y): y\in D,\quad |x|\le R(y)\},\qquad H(y)=-R(y)^2/2.
$$
Here $D$ is the projection onto $\mathbb R^d$ and $R$ is even concave. We work with sufficiently smooth positive-curvature bodies from the second iterate onward. For these $R=0$ on $\partial D$. The Hessian of interest is $D^2H$, not the curvature of $R$ itself.

We record the regularity facts used below. On $u\ne0$,
$$
D^2 h_{\Gamma K}(u)=\frac{2}{|u|}\int_{K\cap u^\perp} pp^t\,d\mathcal H^{n-1}(p).
\tag{1}
$$
This follows by differentiating $|\cdot|$ in distributions and then using continuity of the right side, obtained by polar integration in the hyperplanes. It is positive definite on $u^\perp$. If the radial function of $K$ is $C^m$ on the sphere, the integral is $C^m$ in $u$ by local smooth rotations, with continuous dependence in these norms. Thus $\Gamma$ gains two derivatives, starting at $m=0$. Positive curvature permits passage between support and radial functions at the same regularity with continuous dependence: for a $C^{m+2}$ support function the inverse Gauss map $\nabla h$ is $C^{m+1}$, its radial projection is a diffeomorphism, and the normal field in radial coordinates gives the first derivatives of the radial function. In particular two iterates of centrally symmetric convex bodies converging to a full-dimensional limit converge in $C^4$ and have positive curvature. These observations also apply after scalar normalizations depending continuously on the body.

For $C^4$ positive-curvature reflected bodies, $H$ is $C^2$ up to $\partial D$ and these derivatives depend continuously on the body in the following precise sense: for $K_i\to K$ in $C^4$ and $y_i\in D_i$ tending to $y\in D$, each derivative through order two at $y_i$ tends to its counterpart at $y$. Indeed use the squared gauge $P(x,y)=\|(x,y)\|_K^2$ near the boundary. It is $C^4$, even in $x$, and has positive definite Hessian there by homogeneity and positive curvature. The function $P(\sqrt{s},y)$ is $C^2$ for $s\ge0$, also with convergence in $C^2$ near $s=0$, by the even Taylor formula (or twice integrating the second derivative in $x$). Its $s$-derivative is positive, including at zero. The implicit differentiation formulas for $P(\sqrt{s},y)=1$ therefore extend to the boundary, giving the assertion with $s=R(y)^2$.

Put $L=\Gamma K$, and use $H_L,R_L,D_L$ for its analogous data. At
$$
h(z)=h_L(1,z),\qquad y'=\nabla h(z),\qquad A(z)=h(z)-z\cdot\nabla h(z),
$$
we have $A(z)=R_L(y')$, $\nabla R_L(y')=-z$. These points cover the interior of $D_L$ by the normal parametrization of the upper graph. With
$$
W_z(y)=R(y)^2-(z\cdot y)^2,\quad U_z=\{y\in D:W_z(y)>0\},\quad
M_z=\int_{U_z} yy^t\,dy ,
$$
integration over $x$ and (1) give
$$
A(z)=\int_{U_z}W_z\,dy,\qquad D^2h(z)=2M_z,\qquad
\boxed{D^2 H_L(y')=\tfrac12 A(z)M_z^{-1}-zz^t.}
\tag{2}
$$

## 2. Entry into the positive cone

We show that $D^2H_L\ge c_K I$ on $\operatorname{int} D_L$ whenever $K$ is $C^2$ with positive curvature. The input $H$ need not be convex.

Write $z=tw$, $|w|=1$, $t>0$. With constants depending only on $K$, inclusion between two balls gives
$$
A(z)\asymp(1+t)^{-1},\qquad \|M_z\|\lesssim(1+t)^{-1}.
\tag{3}
$$
We will use
$$
|M_z z|\lesssim (1+t)^{-2},\qquad
A(z)-2z^tM_z z\gtrsim (1+t)^{-3}.
\tag{4}
$$
For the first estimate only $t\ge1$ matters. In variables $y=b+s w/t$, $b\in w^\perp$, the component along $w$ has the asserted order by boundedness of $s$ and the Jacobian $1/t$. For the transverse component, the integral is
$$
\frac1t\int s\left[\int_{w^\perp}b\,1_{\{(s,b+s w/t)\in K\}}\,db\right]ds .
$$
Compare to the zero integral obtained by using $(s,b)$ instead. The two domains in the $(s,b)$-space, with the orthogonal variables understood as above, differ in volume by $O(1/t)$: use the triangle inequality for the gauge of $K$ and the uniform bound on $|s|$ to sandwich the perturbed domain between $(1\pm C/t)$ times the unperturbed section for large $t$. This proves the first assertion.

For the second, form the lifted body
$$
\widetilde K=\{(s,q,y)\in\mathbb R\times\mathbb R^2\times\mathbb R^d:\ s^2+|q|^2\le R(y)^2,\ y\in D\}.
$$
It is uniformly strongly convex in the sense that a ball centered at the midpoint of any two of its points, of radius $c$ times their squared distance, lies in $\widetilde K$. Indeed its squared gauge is $P(\sqrt{s^2+|q|^2},y)$, where $D^2P\ge cI$ away from the origin by homogeneity and positive curvature. The additional angular eigenvalues are $P_x(r,y)/r\ge c$ by evenness. The midpoint estimate follows by integration along segments (also through zero by continuity of the gradient) and the triangle inequality for the gauge.

Let $S(s,\ell)$ be the $(d+1)$-volume in $(q,b)$ of the section of $\widetilde K$ at $y=b+\ell w$, $b\perp w$, with $s$ fixed. It is even and nonincreasing in $|\ell|$ by the Brunn–Minkowski inequality, since $S(s,\cdot)^{1/(d+1)}$ is concave on its support. Uniformly for $|s|,|\ell|$ small,
$$
S(s,0)^{1/(d+1)}-S(s,\ell)^{1/(d+1)}\ge c'\ell^2 .
$$
Indeed the middle section contains the average of the two sections at $\pm\ell$ plus a ball of radius $c''\ell^2$, by the midpoint estimate. The three sections have volumes uniformly bounded below in this range. Concavity therefore bounds the rate of decrease of $S$ in $|\ell|$ below by a constant times $|\ell|$, also for one-sided derivatives there.

By integration in $q$ we have
$$
tA(tw)=\pi^{-1}\int_{\mathbb R} S(s,s/t)\,ds .
$$
The derivative of the left side is $A-2z^tM_z z$ by differentiation of the positive part in (2). The zero level has measure zero, being on the boundary of the section defining $U_z$. On the right take forward differences, using nonnegativity and Fatou's lemma. Restricting to $|s|\le c_0t/(1+t)$ with $c_0$ small yields a lower bound by a positive constant times
$\int_{|s|\le c_0t/(1+t)}s^2/t^3\,ds$. This proves (4).

By the rank-one inverse formula the matrix in (2) is positive definite and its inverse is
$$
\frac2A\left(M_z+\frac{2M_z zz^tM_z}{A-2z^tM_z z}\right).
$$
This is uniformly bounded by (3)–(4), including at $z=0$ by (2). Consequently sufficiently late iterates have $0<cI\le D^2H\le CI$ on their entire projection.

## 3. Two matrix inequalities

For every $z$, with the notation of (2), we claim
$$
D^2H\ge P_0>0\quad\Longrightarrow\quad
P_0\ \le\ D^2 H_L(y')\ \le\
\frac{\int_{U_z}W_z D^2H\,dy}{\int_{U_z} W_z\,dy}.
\tag{5}
$$
The upper estimate follows by setting $Q=zz^t$ and $\psi=\nabla H+Qy=-\nabla W_z/2$. Integrations by parts give
$$
\int_{U_z} y\psi^t\,dy=\frac A2 I,\qquad
\int_{U_z}\psi\psi^t\,dy=\frac12\int_{U_z}W_z(D^2H+Q)\,dy.
$$
There is no boundary term as $W_z=0$ on $\partial U_z$. The positive matrix of second moments of $(y,\psi)$ gives $\int\psi\psi^t\ge(A^2/4)M_z^{-1}$ by the Schur complement. Now use (2).

To prove the lower estimate put $B=P_0+Q$ and change coordinates $a=B^{1/2}y$. Then
$$
W_z(y)=-|a|^2-V(a),\qquad V(a)=2H(y)-y^tP_0y
$$
with $V$ even convex on $D'=B^{1/2}D$. Write $\Omega=B^{1/2}U_z$. For every unit vector $v$ we have
$$
\int_\Omega (v\cdot a)\,\partial_v V(a)\,da\ge0.
\tag{6}
$$
In fact, for fixed $t>0$ the function
$$
F(\ell)=\int_{v^\perp}(-t^2-|b|^2-V(\ell v+b))_+\,1_{D'}(\ell v+b)\,db
$$
is even nonincreasing for $\ell\ge0$: it is the slice volume of the convex set with extra coordinate $u\ge0$, $u+t^2+|b|^2+V(\ell v+b)\le0$, $\ell v+b\in D'$. At $\ell=t$ the integrand is zero on the boundary of $D'$, since $W_z\le0$ there. Taking forward differences at $t$, retaining only $b$ with $tv+b\in\Omega$, gives
$$
0\ge \liminf_{\eta\downarrow0}\frac{F(t+\eta)-F(t)}{\eta}
\ge -\int_{\{b:tv+b\in\Omega\}}\partial_v V(tv+b)\,db .
$$
For the last inequality the quotients on the retained set are bounded below by $-\|\nabla V\|_\infty$ when the shifted point stays in $D'$, and by $-\|\nabla V\|_\infty-2t-\eta$ if it exits, by comparison at the exit point using $W_z\le0$. Evenness and integration in $t$ prove (6). Integrating by parts with $W_z=-|a|^2-V$ now gives
$$
2\int_\Omega (v\cdot a)^2\,da\le\int_\Omega W_z(B^{-1/2}a)\,da .
$$
Equivalently $2M_z\le A B^{-1}$; (2) proves (5).

## 4. A strict two-step improvement

For the bodies under consideration let $b(K)$ be the least $b\ge1$ such that
$$
P_0\le D^2H\le bP_0 \quad\text{throughout } D
\tag{7}
$$
for some positive definite matrix $P_0$. This minimum is attained by compactness, since (7) at the origin bounds $P_0$ above and away from zero for bounded $b$. It is invariant under block changes $(x,y)\mapsto(\lambda x,Ty)$ since the Hessian transforms by a fixed congruence and scalar. It is continuous on $C^4$ positive-curvature bodies with strictly positive $D^2H$: the convergence of Hessians up to the moving boundary established in Section 1 gives the lower bound by taking convergent minimizing matrices, and for the upper bound any fixed feasible matrix works with arbitrarily small relaxations of both inequalities. We have $b=1$ exactly for the block ellipsoids, by evenness and $H=0$ on $\partial D$.

By (5), $b(\Gamma K)\le b(K)$. We show
$$
b(\Gamma^2 K)<b(K)\qquad\text{if }b(K)>1.
\tag{8}
$$
Normalize a minimizing $P_0$ to $I$, put $b=b(K)$, $L=\Gamma K$, and let $E=\ker(bI-D^2H_L(0))$. At $z=0$ in (5), $W_0$ is positive throughout the interior of $D$. Thus for every $v\in E$ we have $D^2H(y)v=bv$ throughout $D$, since $bI-D^2H(y)$ is positive semidefinite. In particular, writing $P_E$ for orthogonal projection,
$$
D^2H\ge I+(b-1)P_E.
$$
This lower bound propagates through both steps. Also $E\ne\mathbb R^d$, since otherwise $b(K)=1$.

For $L$, the Hessian is therefore identically $bI$ on $E$ with no mixed terms, and bounded above by $bI$. In some fixed neighborhood of its projection center it is bounded by $(b-\delta)I$ on $E^\perp$ for a $\delta>0$. Every weight $W_z$ in the next application of (5), normalized to mass one, assigns that neighborhood mass bounded below uniformly in $z$. Indeed its total mass is $O((1+|z|)^{-1})$ by (3), while on a small centered ball intersected with $|z\cdot y|\le c$ it is bounded below by a fixed positive number, and this region has volume at least $c'/(1+|z|)$. Hence for some $\delta'>0$,
$$
b P_E+P_{E^\perp}\le D^2H_{\Gamma^2 K}
\le bP_E+(b-\delta')P_{E^\perp}.
$$
This proves (8).

## 5. Compactness and conclusion

Discard finitely many initial iterates to enter the positive cone. Choose block coordinates giving $I\le D^2H\le b_0I$ there and keep these coordinates thereafter, rescaling each body by an overall dilation to give $R(0)=1$. This scaling does not change $D^2H$ at corresponding points, and (5) propagates the same bounds. Along each ray in $D$ integration twice gives
$$
1-b_0|y|^2\le R(y)^2\le1-|y|^2 .
$$
The same inequalities at the ray endpoint show that the bodies lie between a fixed ellipsoid and the unit ball. By compactness, along a subsequence there is Hausdorff convergence to a full-dimensional body, and two iterates later there is $C^4$ convergence to a positive-curvature body $K_*$ with the same Hessian bounds. The nonincreasing $b$'s have a limit, equal by continuity to both $b(K_*)$ and $b(\Gamma^2 K_*)$. By (8) this limit is one.

Finally, using minimizing coordinates anew at each iterate, the same integrated inequalities with $b_0$ replaced by its own $b$ place it between the unit ball and the concentric ellipsoid $x^2+b|y|^2\le1$. The multiplicative Banach–Mazur distance is at most $\sqrt b$, proving the theorem.
