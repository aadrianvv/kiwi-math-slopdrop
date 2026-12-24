# Modulus support functionals are dense for Kadets’s Lomonosov body in complex \(c_0\)

**Theorem (Kadets–López–Martín–Werner Problem 13.50).** In complex \(c_0\), let
\[
S=\overline{\operatorname{conv}}\{(z,z^2,z^3,\ldots):|z|<1\}.
\]
The nonzero complex linear functionals attaining their maximum modulus on \(S\) are norm dense in \(c_0^*=\ell^1\).

**Source and scope.** This is [Problem 5.1, author manuscript p. 23](https://page.mi.fu-berlin.de/werner99/preprints/na-op-rk2-v4a.pdf#page=23), printed as Problem 13.50 in [Kadets–López–Martín–Werner, *Norm attaining operators of finite rank* (2020), p. 185](https://doi.org/10.1515/9783110656756-013). [Golinskii–Kadets (2021), introduction](https://arxiv.org/pdf/2008.00845#page=2) trace the example and unofficial question to 2003. They prove existence of many support functionals via Cantor sets carrying Rajchman measures (Theorem 4.1), and explicitly leave this norm-density question open (Remark 4.3, [p. 10](https://arxiv.org/pdf/2008.00845#page=10)). We use their Salem–Bari Cantor input, not a new existence claim. The new point is constructing norm-near-identity peak maps for the disk. This theorem is for the specified body only. [Luo, arXiv:2610.36771, Theorem 1.1](https://arxiv.org/html/2610.36771v1#Thmtheorem1) provides a *different* closed bounded convex body in complex \(c_0\) with no nonzero modulus support functionals, and its introduction cites the earlier existence result for \(S\), not density.

Write \(W^+=\{f(z)=\sum_{j\ge0}a_jz^j:\|f\|_W=\sum_{j\ge0}|a_j|<\infty\}\), with its usual unital Banach algebra norm. A probability \(\nu\) on the circle is called Rajchman if \(\int \zeta^j\,d\nu(\zeta)\to0\) as \(|j|\to\infty\).

## 1. A Cantor probability usable at every angular scale

Let \(\xi=2/101\) and let \(\mu_0\) be the equal-weight middle-ratio Cantor probability on \([0,1]\), whose two similarities are \(x\mapsto \xi x\) and \(x\mapsto 1-\xi+\xi x\). Set \(s=\log 2/\log(1/\xi)<1/4\). The \([0,1]\to\mathbb T\) pushforward \(x\mapsto e^{2\pi i x}\) is Rajchman: this is the Salem criterion in the **rational** case due to Bari, stated explicitly in [Golinskii–Kadets, §4, p. 9](https://arxiv.org/pdf/2008.00845#page=9), since \(1/\xi=101/2\) is not an integer. Restrict \(\mu_0\) to the left-then-right second-level cylinder \([\xi(1-\xi),\xi]\) and renormalize to get \(\mu\), with support \(E\Subset(0,1)\). A measure with bounded Borel density with respect to a finite positive Rajchman measure is also Rajchman: approximate the density in \(L^1\) by trigonometric polynomials and use finitely many translates of the original coefficients. This applies to the cylinder restriction on the circle because the cylinder lies in a strict interior subinterval, on which the circle map is injective.

In fact \(\int e^{ivx}\,d\mu(x)\to0\) as \(|v|\to\infty\) on the real line. Write \(v=2\pi n+b\), \(0\le b<2\pi\). The functions \(e^{ibx}\) on the support interval extend to a compact family of continuous periodic functions on \([0,1]\): multiply by a fixed smooth cutoff equal to one on the interval and zero near 0 and 1. Uniformly approximate this compact family by a finite net of trigonometric polynomials, and use decay at integer frequencies for each net element. Thus for every fixed \(\delta>0\), the angular pushforward \(\nu_\delta\) under \(x\mapsto e^{i\delta x}\) is Rajchman. No invariance under nonlinear changes of angle is needed.

The probability \(\mu\) is uniformly \(s\)-regular on \(E\): there are constants \(c,C>0\) such that \(cr^s\le\mu([x-r,x+r])\le Cr^s\) for \(x\in E,\ 0<r\le1\). Indeed, at \(r\asymp \xi^k\), the ball contains a cylinder of diameter at most \(r\) containing \(x\), and meets only boundedly many level-\(k\) cylinders because they have pairwise gaps at least \((1-2\xi)\xi^{k-1}\). Their masses are the corresponding powers of \(1/2=\xi^s\); taking a fixed cylinder and renormalizing changes only constants.

## 2. Peak functions converging to the identity in Wiener norm

We show that for every sufficiently small \(\delta>0\) there is \(g_\delta\in W^+\) such that
\[
g_\delta(0)=0,\qquad
g_\delta=1\text{ on }E_\delta:=\{e^{i\delta x}:x\in E\},\qquad
|g_\delta|<1\text{ on }\overline{\mathbb D}\setminus E_\delta,\qquad
\|g_\delta-z\|_W\longrightarrow0. \tag{1}
\]
Use \(T(z)=(1-z)/(1+z)\) and write \(H=\{\Re t>0\}\). On the circle \(T(e^{i\delta x})=-i\tan(\delta x/2)\). Let \(\lambda_\delta\) be the image of \(\mu\) by \(x\mapsto-\tan(\delta x/2)/\delta\), with support \(D_\delta\subset[-2,2]\). For \(0<\delta<1/10\) these coordinate maps have uniformly bounded slopes bounded away from zero in absolute value on \([0,1]\), so the same two-sided \(s\)-regular bounds hold on \(D_\delta\) with uniform constants. These real-line coordinates are used only to build the function; its peak set will be the original angular pushforward.

For \(t\in H\) define
\[
F_\delta(t)=\int(t-iy)^{-1/2}\,d\lambda_\delta(y),\qquad
G_\delta(t)=F_\delta(t)^{-2},\qquad a=1-2s>1/2. \tag{2}
\]
The square roots use the branch positive on the positive real half-axis. The summands lie in the open sector \(|\arg|<\pi/4\), with real parts at least \(2^{-1/2}\) times their moduli. Hence \(F_\delta\) is nonzero and \(G_\delta\) maps \(H\) to \(H\). Differentiation under the integral is valid on compact subsets of \(H\).

For \(d=\operatorname{dist}(t,iD_\delta)\le1\), the ball of radius \(d\) centered at a nearest support point has mass \(\gtrsim d^s\), and on it \(|t-iy|\le2d\). Thus \(|F_\delta(t)|\gtrsim d^{s-1/2}\). Conversely, the regularity upper bound gives \(\lambda_\delta\{y:|t-iy|\le r\}\lesssim r^s\) for \(d\le r\le 1\), by centering at that same nearest support point and doubling the radius. Summing annuli for the derivative yields
\[
|F_\delta'(t)|\lesssim d^{s-3/2},\qquad
|G_\delta(t)|\lesssim d^a,\qquad |G_\delta'(t)|\lesssim d^{a-1}. \tag{3}
\]
All constants are uniform in \(\delta\). On bounded regions with \(d\ge1\) the sector estimate bounds \(|F_\delta|\) below uniformly and the derivative is bounded. In the closed right half-plane outside a fixed large disk, the binomial expansion gives
\[
G_\delta(t)=t-i\int y\,d\lambda_\delta(y)+O(|t|^{-1}),\qquad
G_\delta'(t)=1+O(|t|^{-2}). \tag{4}
\]
Indeed \(F_\delta(t)=t^{-1/2}(1+i\int y\,d\lambda_\delta(y)/(2t)+O(t^{-2}))\), with the bracket given by a convergent power series in \(1/t\) on a uniform disk. The factorization uses the chosen branch on positive real \(t\) first and then analytic continuation in the large-\(|t|\) half-plane. This also justifies differentiation of (4).

Off \(iD_\delta\), the boundary values are obtained by the ordinary local analytic extensions of the integrand, whose cuts run horizontally to the left of \(iy\), and \(F_\delta\) remains nonzero by the closed sector bound. At \(iD_\delta\), (3) gives continuous value zero for \(G_\delta\). Its finite zeros on \(\overline H\) are exactly \(iD_\delta\). The estimates also show
\[
\sup_{\overline H}|G_\delta(t)-t|\le C,\qquad
|G_\delta'(t)|\le C(1+(\Re t)^{a-1})\quad(t\in H).
\]
In particular \(|G_\delta(t)-G_\delta(w)|\le C(h+h^a)\) for \(h=|t-w|>0\): move each point horizontally to the right by \(h\), integrate the derivative bound on these segments, and join the displaced points along a segment with real part at least \(h\). Use continuity to include endpoints on the imaginary axis. The rescaled map \(J_\delta(t)=\delta G_\delta(t/\delta)\) therefore has
\[
|J_\delta(t)-t|\le C\delta,\qquad
|J_\delta(t)-J_\delta(w)|\le C(h+\delta^{1-a}h^a),
\]
and \(J_\delta'(t)=1+O(\delta^2/|t|^2)\) for \(|t|\) larger than a fixed multiple of \(\delta\).

Now \(u_\delta=T^{-1}\circ J_\delta\circ T\) is holomorphic on the disk, maps it into itself, and extends continuously to its closure with \(u_\delta(-1)=-1\) by (4). Its \(1\)-level set is exactly \(E_\delta\), because \(T^{-1}(0)=1\) and \(J_\delta\) vanishes precisely on \(i\delta D_\delta=T(E_\delta)\). The identity
\[
|T^{-1}(v)-T^{-1}(w)|=\frac{2|v-w|}{|1+v||1+w|}
\]
on \(\overline H\) gives \(\|u_\delta-z\|_\infty\le2C\delta\). On \(|1+z|\ge1/8\) the exact difference formula for \(T(z)-T(w)\) bounds \(T\)'s Lipschitz constant for pairs there, so the preceding Hölder bound gives a uniform \(C^a\) seminorm for \(u_\delta\) on that region. On the convex disk intersection \(|1+z|<1/4\), \(|T(z)|\) is bounded away from zero and \(|1+J_\delta(T(z))|\ge |1+T(z)|-C\delta\ge |1+T(z)|/2\) for small \(\delta\). Since \(1+T(z)=2/(1+z)\), the factor \(|T'(z)|=2/|1+z|^2\) is canceled in
\[
u_\delta'(z)=\frac{-2 J_\delta'(T(z))T'(z)}{(1+J_\delta(T(z)))^2}.
\]
Thus \(u_\delta\) is uniformly Lipschitz there, including the boundary by continuity. Any pair not jointly in one of these two regions is separated by at least \(1/8\), so \([u_\delta]_{C^a(\overline{\mathbb D})}\) is uniform.

For any \(1/2<b<a\), interpolation of \(\min(2\|u_\delta-z\|_\infty,C h^a)\) shows \(u_\delta-z\to0\) in \(C^b(\mathbb T)\). The Wiener bound follows directly: on \(2^k\le |n|<2^{k+1}\), the Fourier multiplier of the difference at angular shift \(\pi/2^{k+1}\) has modulus uniformly bounded below. Parseval bounds the block's coefficient \(\ell^2\) norm by \(O(2^{-kb}[f]_{C^b})\), and Cauchy–Schwarz bounds its \(\ell^1\) norm by \(O(2^{-k(b-1/2)}[f]_{C^b})\). This sums, with the constant coefficient bounded by \(\|f\|_\infty\). For analytic continuous disk functions the negative Fourier coefficients vanish, by passing to boundary limits from smaller circles. Consequently \(\|u_\delta-z\|_W\to0\).

To make the peak strict, put \(v_\delta=(1-\delta)u_\delta+\delta\). The strict convexity of the closed unit disk gives \(|v_\delta|<1\) except where \(u_\delta=1\), and \(v_\delta\to z\) in \(W^+\). Let \(b_\delta=v_\delta(0)\); then \(b_\delta\to0\). The disk automorphism
\[
M_\delta(w)=\frac{1-\overline b_\delta}{1-b_\delta}
    \frac{w-b_\delta}{1-\overline b_\delta w}
\]
fixes 1 and sends \(b_\delta\) to zero. With \(g_\delta=M_\delta(v_\delta)\), a Neumann series in \(W^+\) gives \(\|g_\delta-v_\delta\|_W=o(1)\): the norms \(\|v_\delta\|_W\) stay bounded and \(|b_\delta|\to0\). This proves (1).

## 3. Approximation of every functional and the norm-attainment certificate

Identify \(f\in\ell^1\) with \(f(z)=\sum_{j\ge1}a_jz^j\). Directly from the generating points and convexity,
\[
\sup_{x\in S}|f(x)|=\sup_{z\in\mathbb D}|f(z)|=\sup_{\zeta\in\mathbb T}|f(\zeta)|.
\]
If \(p\) is a nonzero polynomial with \(p(0)=0\), choose \(\zeta_0\in\mathbb T\) maximizing \(|p|\) and put
\[
q_\delta(z)=p\!\left(\zeta_0 g_\delta(\overline{\zeta_0}z)\right).
\]
This is in \(W^+\), vanishes at zero, and converges to \(p\) in Wiener norm by the Banach algebra product estimate and the isometry under rotation of the argument. Since \(g_\delta\) maps the disk into itself, \(q_\delta\) has supremum modulus \(|p(\zeta_0)|\); on \(\zeta_0 E_\delta\) it is identically \(p(\zeta_0)\). Outside that set its modulus is strictly smaller, by (1) and the maximum modulus principle. In particular \(q_\delta\ne0\).

Let \(\nu\) be the rotation by \(\zeta_0\) of the angular probability \(\nu_\delta\) in §1; it remains Rajchman. Its moment vector \(y=(\int\zeta^j\,d\nu(\zeta))_{j\ge1}\) lies in \(c_0\). For \(0<r<1\), \((r^jy_j)_{j\ge1}\in S\) by averaging the generating vectors for \(z=r\zeta\) (their dependence on \(\zeta\) is norm-continuous in \(c_0\), so use finite convex approximations). As \(r\uparrow1\) these vectors converge to \(y\) in \(c_0\): truncate to finitely many coordinates and use \(y_j\to0\) for the tail. Therefore \(y\in S\), and absolute convergence permits integration of the Taylor series to give \(q_\delta(y)=\int q_\delta(\zeta)\,d\nu(\zeta)=p(\zeta_0)\). Each \(q_\delta\) is a modulus support functional for \(S\). Nonzero zero-constant polynomials are dense in the zero-constant Wiener algebra, so this proves the theorem. The identical composition and moment argument, allowing constant terms and adjoining the zeroth moment \(1\), also gives density for the unquotiented Golinskii–Kadets version; the stated theorem is precisely the harder zero-constant formulation.
