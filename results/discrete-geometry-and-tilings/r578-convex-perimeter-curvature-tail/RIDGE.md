# Local concentration of the curvature tail on actual ridges

A refinement of [CURVATURE.md](CURVATURE.md). Throughout, $K\subset\mathbb R^d$ is any compact convex body with interior, $d\ge2$. In particular, no stratification by smooth pieces or local finiteness of the ridge set is assumed.

## 1. Statement

Use the definitions of $K_t,O_t,C_\lambda,H,q(K)$ in CURVATURE. Put $k=d-2$. Write $N_x=N_K(x)$ for the outer normal cone of $K$ at $x\in\partial K$ and define
$$
 \Sigma=\{x\in\partial K:\dim N_x=2\},\qquad W_x=\operatorname{span} N_x
 \quad(x\in\Sigma).
$$
In $W_x$ the arc of unit normals has length $\omega(x)\in(0,\pi)$. Put
$$
 c(x)=\tan(\omega(x)/2)-\omega(x)/2,\qquad
 \nu=c\,\mathcal H^k\!\restriction\Sigma .
$$

**Theorem.** With the normalization of Hausdorff measure agreeing with Lebesgue measure on planes (counting measure in dimension zero), $\nu$ is finite,
$$
 q(K)=\nu(K),\qquad
 \boxed{\quad t^{-2}{\bf1}_{K\setminus O_t}\,dx,\quad
 \lambda^2{\bf1}_{K\setminus C_\lambda}\,dx,\quad
 \lambda^2{\bf1}_{\{x\in K:H(x)>\lambda\}}\,dx
          \ \rightharpoonup\ \nu\quad}
 \tag{R1}
$$
as $t\downarrow0$ or $\lambda\to\infty$, respectively, in the weak sense of finite measures on $K$. In particular
$$
               (2-p)H^p\,dx \ \rightharpoonup\ 2\nu
                               \qquad (p\uparrow2).
 \tag{R2}
$$
For a polytope the integral is a sum over $(d-2)$-faces with constant weight $c$ on each relative interior. For general bodies, $q=0$ exactly when $\mathcal H^k(\Sigma)=0$. This vanishing test alone does not imply strong $L^2$ integrability.

## 2. The support loss at the perimeter coefficient

Write $S(A)$ for surface area measure on the unit sphere, $h_A$ for the support function, and $B$ for the Euclidean unit ball. After translating an inball of $K$ to zero, put
$$
 g(u)=\max\left\{\sum_i b_i:\ b_i\ge0,\ |v_i|=1,\
        \sum_i b_i v_i=u,\quad \sum_i b_i h_K(v_i)=h_K(u)\right\}
 \qquad (|u|=1)
$$
over finite sums. For **any** supporting point $x$ in direction $u$, the last constraint means exactly that all $v_i$ with $b_i>0$ lie in $N_x$. We will use
$$
              2q(K)=\lim_{s\downarrow0}\frac1s
                        \int (g-1)\,dS(K+sB).
 \tag{R3}
$$

Here is a direct argument for (R3). For small $t\ge0$, $h_{K_t}(u)$ is the minimum of $\sum_i b_i(h_K(v_i)-t)$ with just the first three constraints above. Indeed the polar of $K_t$ is the convex hull of $v/(h_K(v)-t)$ for unit $v$; take its gauge at $u$. By Carathéodory, at most $d+1$ terms are needed in this minimum, and $d+2$ in the maximum by conic Carathéodory applied to $(v,h_K(v),1)$. The sums of weights are uniformly bounded by positivity of $h_K-t$. Thus the extrema exist, and
$$
         g_t(u)=(h_K(u)-h_{K_t}(u))/t\downarrow g(u)
                      \qquad (t\downarrow0).
$$
Monotonicity follows from concavity of the minimum, the lower bound by testing a maximizing decomposition for $g$, and the upper limit by passing to convergent minimizing decompositions: they give $g_t\le\sum_i b_i$ and in the limit satisfy the last constraint. In particular $g$ is Borel and bounded, and $g\ge1$.

Fix $s\ge0$ and put $A=K+sB$, $A_t=K_t+sB$. At a regular boundary point $y\in\partial A$ with normal $u$, take the point $\alpha_t y\in\partial A_t$ on its ray and any unit outer normal $u_t$ there. The inclusion $(1-Ct)A\subset A_t\subset A$ gives $\alpha_t\to1$, and regularity gives $u_t\to u$. Supporting inequalities give
$$
       \frac{g_t(u)}{u\cdot y}\le\frac{1-\alpha_t}{t}
                              \le\frac{g_t(u_t)}{u_t\cdot y}.
$$
For fixed small $b>0$ and $t<b$, $g_t(u_t)\le g_b(u_t)\to g_b(u)$. Let $b\downarrow0$. By radial integration and domination, using the full surface measure of regular points,
$$
 \lim_{t\downarrow0}\frac{|A|-|A_t|}{t}
 =\lim_{t\downarrow0}\int_{\partial A}
       \frac{1-\alpha_t^d}{dt}(u\cdot y)\,d\mathcal H^{d-1}(y)
 =\int g\,dS(K+sB).
$$
These are polynomials in $s$ of bounded degree on the left before the limit, so their coefficients converge by interpolation. The coefficient of $s$ is $-\left.\frac d{dt}P(K_t)\right|_{0+}$. The polynomial $\int1\,dS(K+sB)=P(K+sB)$ has coefficient $2\pi V_{d-2}(K)$ there, by Steiner's formula. The constant term of the difference vanishes since $g=1$ whenever the supporting point is regular. This proves (R3).

## 3. Normal strata and coarea on an outer parallel surface

For $l\ge2$ the set $\Sigma_{\ge l}=\{x:\dim N_x\ge l\}$ is Borel and covered by countably many compact Lipschitz graph patches over $(d-l)$-planes. To see this choose independent unit prototypes $w_i$ from a countable dense set and a small rational radius $\delta>0$. Require that $N_x$ contain a unit vector within $\delta$ of each $w_i$ (closed balls). These are compact conditions by the closed normal graph. For $x,y$ in the patch,
$$
                |w_i\cdot(x-y)|\le\delta |x-y|
$$
by testing the two supporting inequalities. With $W=\operatorname{span}\{w_i\}$ and $L=W^\perp$, choose $\delta$ small enough, relative to the smallest singular value of the prototype matrix, that these normals are independent and $|\pi_W(x-y)|\le |x-y|/2$. This gives the graph property and an exhaustive family by approximating independent normals. We can also ensure that $\pi_{W_x}|_W$ is nonsingular for $l=2$, $x\in\Sigma$ on that patch. Here $\pi$ denotes orthogonal projection. For $l>d$ the stratum is empty.

Thus $\mathcal H^k$ on $\Sigma$ is $\sigma$-finite, and $\mathcal H^k(\Sigma_{\ge3})=0$. Split $\Sigma$ into disjoint Borel pieces of these graphs. On each piece write $x=X(a)$ with $\pi_L X(a)=a$. At almost every base point the Lipschitz graph is differentiable on an extension and the domain has density one. There the tangent plane is $T_x=W_x^\perp$: every outer normal annihilates each graph tangent by testing the supporting inequality along point sequences approaching in opposite base directions. The spaces $W_x$ and arc lengths $\omega(x)$ are measurable, for instance by taking the extreme pair of normals of maximal separation in the compact normal fibers. More explicitly, the angle maximum is upper semicontinuous on the boundary; on $\Sigma$ the maximizing unordered pair is unique. Restricting the maximization to any closed family of unordered pairs again gives an upper semicontinuous maximum (use $-\infty$ if empty), so the pair is Borel there.

Put $Z=\partial(K+B)$ and for $z\in Z$ let $p(z)$ be the nearest point of $K$, $\theta(z)=z-p(z)$. For $0<s\le1$ the map
$$
                      F_s(z)=p(z)+s\theta(z)
$$
is a Lipschitz bijection onto $\partial(K+sB)$ with the same normal $\theta(z)$. Indeed the unit normal along this outer normal ray is unique and the projected foot is unchanged. The area formula transforms the integral in (R3) into
$$
        \int_Z (g(\theta(z))-1)J_{d-1}F_s(z)\,d\mathcal H^{d-1}(z),
$$
where Jacobians are tangential.

Write $A=D_Z p$ almost everywhere. The projection is firmly nonexpansive, so $|Av|^2\le v\cdot Av$ on tangent vectors (differentiate the two projection inequalities). This implies $\|A\|\le1$ and $\operatorname{ran} A\perp\ker A$ by inserting $v+bw$ for arbitrary $b$ and $w\in\ker A$. On $p^{-1}(\Sigma_{\ge2})$ the rank is at most $k$ almost everywhere, and on $p^{-1}(\Sigma_{\ge3})$ it is less than $k$ almost everywhere for $d\ge3$. Indeed, if the image of a measurable subset has zero $\mathcal H^j$ measure, applying coarea to each coordinate $j$-projection of $p$ gives vanishing of all $j$-minors there almost everywhere. Apply this with $j=d-1$ and then $j=k$.

Outside $p^{-1}(\Sigma_{\ge2})$ the integrand vanishes. At rank at most $k$,
$$
 0\le \frac{J_{d-1}F_s}s
    =\frac{J_{d-1}((1-s)A+sI)}s\le1,\qquad
 \frac{J_{d-1}F_s}s\longrightarrow J_k A .
$$
Indeed take an orthonormal basis ending with a unit kernel vector. Its image is $s$ times itself, and all other images have length at most one. After dividing by $s$, the limiting parallelepiped has volume $J_k A$ by perpendicularity to the kernel at rank $k$, or zero at lower rank. Use $J_0=1$. Dominated convergence gives
$$
 2q(K)=\int_{p^{-1}(\Sigma)}(g(\theta(z))-1)J_kp(z)\,d\mathcal H^{d-1}(z)
 =\int_\Sigma\int_{N_x\cap S^{d-1}}(g(u)-1)\,d\mathcal H^1(u)\,d\mathcal H^k(x).
 \tag{R4}
$$
The second equality is coarea, since $p^{-1}(x)=x+(N_x\cap S^{d-1})$. To justify it directly on each graph piece, apply coarea on $Z$ to $p_L=\pi_Lp$ and use $J_kp=J_kX(p_L)J_kp_L$ almost everywhere on the preimage of the piece. This identity follows from $p=X(p_L)$ there by the chain rule at density points, using a Lipschitz extension. Above the null set of nondifferentiable base points $J_kp_L=0$ almost everywhere by coarea, and the Lipschitz inverse bound $|p(z)-p(z')|\le C|p_L(z)-p_L(z')|$ on the piece implies $J_kp=0$ there as well by differentiation at density points. The area formula for $X$ completes the calculation. For $k=0$ it is just counting the disjoint fibers.

For $x\in\Sigma$ and an arc direction $u$ at signed angle $\phi$ from the bisector, projection of any admissible decomposition onto the bisector gives $g(u)\le\cos\phi/\cos(\omega/2)$, attained by using the two endpoints. The inner integral in (R4) is therefore $2\tan(\omega/2)-\omega=2c(x)$. This proves the total-mass identity.

## 4. Localization by tangent wedges

For each $x\in\Sigma$, the inward wedge in $W_x$ is
$$
          C_x=\{v\in W_x:u\cdot v\le0\text{ for all }u\in N_x\}.
$$
Write $B_x$ for the unit disk there and $O(C_x)=(C_x\ominus B_x)+B_x$. The opening of this wedge rounds the vertex by a tangent unit circle; the removed area is $c(x)$. Indeed the inward angle is $\pi-\omega$, the distance from the apex to either tangency is $\tan(\omega/2)$, and one subtracts the unit sector of angle $\omega$ from the two right triangles with vertices at apex, tangency and center.

Fix one of the graph pieces over $L$ above, $x=X(a)$, and $w\in W=L^\perp$. If
$$
                    \pi_{W_x}w\in\operatorname{int}C_x\setminus O(C_x),
$$
then $x+tw\in K\setminus O_t$ for all sufficiently small $t>0$. In fact $w$ has strictly negative scalar product with all active unit normals at $x$ and hence on a neighborhood of them. The remaining unit directions have a uniform positive support gap at $x$. On the other hand any center $y\in K_t$ satisfies $u\cdot(y-x)\le-t$ for every active unit normal. Thus $\pi_{W_x}((y-x)/t)\in C_x\ominus B_x$, precluding membership of $x+tw$ in $O_t$.

Let $f\ge0$ be continuous on $K$, extended continuously and nonnegatively to a neighborhood. Restrict to finitely many disjoint compact subsets of the disjoint graph pieces and to $|w|\le M$. The parameter maps $(a,w)\mapsto X(a)+tw$ have volume factor $t^2$ by Fubini, and their restricted images are disjoint for small $t$ by separation. Fatou's lemma followed by $M\to\infty$ gives a lower bound on $\liminf t^{-2}\int_{K\setminus O_t}f$ equal to the sum on those base sets of
$$
                \int f(X(a))\,\frac{c(X(a))}
                         {|\det(\pi_{W_x}|_W)|}\,da .
$$
The inverse determinant is $J_kX(a)$ almost everywhere: the inverse base projection gives $1/|\det(\pi_L|_{T_x})|$, and complementary minors of an orthogonal matrix give equality of the two absolute determinants. By the area formula and inner regularity, exhausting these pieces yields the lower bound $\int f\,d\nu$. Total mass converges by (C7) in CURVATURE and (R4), so applying the lower bound to $\|f\|_\infty-f$ also gives the upper bound. This proves the first convergence of (R1).

The remaining two follow from (C4) and the equality up to null sets of the corresponding level-set complements by nestedness and volume continuity. Finally use the layer-cake identity against $f$. The contribution of bounded levels to $(2-p)\int fH^p$ tends to zero, and above a fixed positive cutoff the tail in (R1) is integrated against $p(2-p)\lambda^{p-3}\,d\lambda$, whose mass tends to two and escapes to infinity. This proves (R2).

## 5. A zero-coefficient body without square integrability

For the last qualification in §1, take the planar convex lower boundary
$$
             f(x)=|x|\,(\log(1/|x|))^{-1/3},\qquad f(0)=0,
                            \qquad |x|\le r=e^{-2}.
$$
It is convex and $C^1$ by differentiation. Complete it to a $C^1$ convex oval by the exterior arc of the circle with center $(0,f(r)+r/f'(r))$ through the two endpoints, using the arc through its top. Indeed the lower circular graph is tangent at the endpoints and gives convex continuations on both sides, while the upper semicircle is concave. This defines $K$ with $\Sigma=\varnothing$.

For small $t$, put $a=(2\log(1/t))^{-1/3}$. All $(x,y)\in K$ satisfy $y\ge a|x|-t^2$: on $t^2\le |x|\le r$ this follows from the formula for $f$, on $|x|\le t^2$ from nonnegativity, and beyond $r$ from the positive minimum there. Every center in $K_t$ thus has vertical coordinate at least $t\sqrt{1+a^2}-t^2$ by the two tilted halfspaces. Every point of $O_t$ has vertical coordinate at least
$$
                       t(\sqrt{1+a^2}-1)-t^2\ge ta^2/4
$$
for small $t$. But the rectangle
$$
              |x|\le ta/20,\qquad ta^2/10\le y\le ta^2/5
$$
lies in $K$: there $f(x)\le 2^{1/3}a|x|$, and the upper boundary is bounded away from zero. Thus $|K\setminus C_{1/t}|\ge |K\setminus O_t|\ge c_0 t^2/\log(1/t)$ for some $c_0>0$. Integrating the tail proves $H\notin L^2(K)$ despite $q(K)=0$.
