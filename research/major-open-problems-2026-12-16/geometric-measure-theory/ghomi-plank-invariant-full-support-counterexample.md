# Noncircular bodies with full-support plank-invariant measures

**Status.** Independently checked within the project; not externally refereed. This answers Ghomi's 2017 question about arbitrary planar measures, not the distinct surface-area rigidity theorem for a three-dimensional convex surface.

**Theorem.** There are centrally symmetric, real-analytic, positively curved nondisks \(K\subset\mathbb R^2\) and absolutely continuous probability measures \(\mu\) with full support \(K\), for which \(\mu(P\cap K)\) is the same for every properly intersecting plank \(P\) of one fixed width \(h\). The width \(h\) is strictly smaller than every width of \(K\); the common mass is strictly between zero and one. This refutes [Ghomi's exact question, MathOverflow 283370 (2017)](https://mathoverflow.net/questions/283370/plank-invariant-measures-on-convex-bodies), even with these extra nondegeneracy requirements.

## 1. A signed measure whose plank masses are already constant

Take \(R=2\), and for a small parameter \(\epsilon\) let \(E_\epsilon\) be the image of the unit disk under \(\operatorname{diag}(1+\epsilon,1)\). Its support function \(b(v)=b_\epsilon(v)\) is even and tends to one smoothly as \(\epsilon\to0\). Let \(\nu\) be the same linear image of the projected uniform probability on the unit sphere in \(\mathbb R^3\). Its one-dimensional projection onto the direction \(v\in\mathbb S^1\) is uniform on \([-b(v),b(v)]\): the original three-dimensional marginal in any direction is uniform on \([-1,1]\) by the spherical area formula.

For \(r>0\), let \(W_r\) be \(r\) times the planar projection of the uniform sphere probability of radius \(r\) in \(\mathbb R^3\). Its marginal in every direction has density \(\frac12\mathbf 1_{[-r,r]}\). The map \(r\mapsto W_r\) is differentiable as a compactly supported distribution, directly by scaling a fixed measure on smooth test functions. Define the compactly supported distribution
\[
 U=\left.\frac{\partial}{\partial r}(W_r*\nu)\right|_{r=R}.
\]
Its support is in \(K_+=R B^2+E_\epsilon\), since \(W_r*\nu\) is supported in \(rB^2+E_\epsilon\). Its projection onto \(v\) is the distributional derivative of the convolution of the two one-dimensional marginals, namely the sum of two translates, with weight one half each, of the \(\nu\)-marginal. Equivalently the marginal density is
\[
 g_v(t)=\frac{1}{4b(v)}
       \bigl(\mathbf 1_{[-h_+(v),h_+(v)]}(t)
              -\mathbf 1_{[-h_-(v),h_-(v)]}(t)\bigr),
 \qquad h_\pm(v)=R\pm b(v).
\tag{1}
\]

For \(|\epsilon|\) small, \(h_\pm>0\) and \(h_\pm+h_\pm''>0\) on the circle; the derivatives are angular. They are support functions of smooth strictly convex centrally symmetric bodies, denoted \(K_\pm\). Indeed the curve \(h(v)v+h'(v)v^\perp\) has derivative \((h+h'')v^\perp\). Its projection onto any fixed direction is uniquely maximal at the point with that normal, showing it is the boundary of the supported convex body. The curve is real analytic in the present case and has positive curvature. The support \(h_+\) gives the stated Minkowski sum. The \(h_-\) body is the common core
\[
 K_-=\bigcap_{v\in\mathbb S^1}\{x: |v\cdot x|\le R-b(v)\}.
\tag{2}
\]
In fact a plank orthogonal to \(v\) of width \(2R\) properly intersecting \(K_+\) has projection interval \([s,s+2R]\) with \(s\in[-R-b(v),-R+b(v)]\); each such interval contains \([-R+b(v),R-b(v)]\). Once we establish that \(U\) is an integrable density, (1) gives it exactly mass \(1/2\) on every such plank, since the omitted lengths from the two shifted intervals have sum \(2b(v)\), as do the included lengths.

## 2. A principal-value lemma

Let \(h>0\) be a smooth planar support function with \(h+h''>0\), and \(a\) a smooth real-valued angular function. Put
\[
 I_\eta(h,a;x)=\operatorname{Re}\int_0^{2\pi}
    \frac{a(\theta)\,d\theta}{h(\theta)-v_\theta\cdot x+i\eta},
 \qquad v_\theta=(\cos\theta,\sin\theta),\quad \eta>0.
\]
As \(\eta\downarrow0\) these integrals converge in \(L^1_{\rm loc}\) to a density \(I(h,a;x)\). On the interior of the supported body there is no principal value: it is the ordinary integral with \(\eta=0\). On the **strict exterior**, the limit is continuous and extends continuously to the boundary **from the exterior side**. The exterior continuity, with the same one-sided meaning, also holds jointly in \(x\) and any smooth finite-dimensional parameters on which \(h,a\) depend, as long as \(h+h''>0\).

Here are the details. A multiple zero of \(h-v\cdot x\) implies \(x=h v+h'v^\perp\), so arises only at the unique supporting direction at a boundary point. Away from such a point, all zeros are simple. Near a simple zero, use the denominator's real part as local integration coordinate and subtract the value of the smooth amplitude at zero on a symmetric coordinate interval. The remaining quotients are bounded and continuous in the parameters after integration; the constant term has zero real integral in that interval. The part away from zeros is ordinary smooth integration.

At a boundary zero fix a parameter neighborhood and let \(\theta_0(x)\) be the nearby minimum direction (including the dependence on the parameters). It exists by the implicit function theorem since the second derivative at a tangency is \(h+h''>0\). The real denominator in a neighborhood of this direction is
\[
 m(x)+s^2,\qquad m(x)=h(\theta_0(x))-v_{\theta_0(x)}\cdot x.
\]
Explicitly take \(s=(\theta-\theta_0)\sqrt{(h-v\cdot x-m)/(\theta-\theta_0)^2}\), extending the under-root factor by Taylor's formula. It is a smooth local coordinate with nonzero derivative. The other directions stay away from zero on a sufficiently small neighborhood. Here \(m<0\) outside, \(m>0\) inside, and \(\nabla_x m=-v_{\theta_0(x)}\ne0\). After cutting off in this coordinate and evenizing the amplitude we need only study
\[
 \operatorname{Re}\int_{-S}^S\frac{A(s)}{s^2+m+i\eta}\,ds
\tag{3}
\]
with \(A\) smooth even and supported inside the interval, also smooth in all parameters. Assume \(|m|<S^2/4\).

If \(m<0\), subtract \(A(q)\) at \(q=\sqrt{-m}\). The mean value bound \(|A(s)-A(q)|\le C|s^2-q^2|\) makes the subtracted integral uniformly bounded, since \(|(s^2-q^2)/(s^2-q^2+i\eta)|\le1\). Its limit on the exterior is the ordinary integral of \((A(s)-A(q))/(s^2-q^2)\), which is jointly continuous up to \(q=0\) by bounded convergence, ignoring the removable values on the zero sets. For the constant term, use
\[
 \int_\mathbb R\frac{ds}{s^2+m+i\eta}=\frac{\pi}{\sqrt{m+i\eta}}
\]
with the square root positive on the positive real axis, and subtract the two tails outside \([-S,S]\). For \(m<0\), the limiting real part of the full integral is zero, so the constant term is also continuous from the exterior up to \(m=0\). If \(m>0\), subtract \(A(0)\), with \(|A(s)-A(0)|\le Cs^2\), and use the same full-line formula and tails. On both sides the absolute value of (3) for every \(\eta>0\) is bounded by \(C(1+|m|^{-1/2})\) off \(m=0\). This bound is locally integrable as a function of \(x\) by the nonzero gradient of \(m\), and the zero set has measure zero. Dominated convergence gives \(L^1_{\rm loc}\) convergence and the claimed continuous exterior extension. In particular, no distribution supported on the boundary is omitted.

For the circular support \(h=H>0\) and a constant \(a\), the limiting integral is zero on the strict exterior \(|x|>H\), hence also zero at the boundary in the exterior extension. Indeed \(\int_0^{2\pi}(z-|x|\cos\theta)^{-1}\,d\theta=2\pi/(\sqrt{z-|x|}\sqrt{z+|x|})\), first by tangent half-angle substitution for real \(z>|x|\), then by continuation to \(\operatorname{Im}z>0\) with the roots specified there by continuity. For \(z=H+i\eta\) the strict-exterior limit is purely imaginary.

## 3. Radon inversion, positivity outside the core, and correction

The one-dimensional marginals (1) give, by Fourier inversion in polar coordinates,
\[
 U=\frac{1}{8\pi^2}
       \bigl(I(h_+,1/b;\cdot)-I(h_-,1/b;\cdot)\bigr)
\tag{4}
\]
as distributions. To see the normalization explicitly, with Fourier transform \(\widehat f(\xi)=\int e^{-ix\cdot\xi}f(x)\,dx\), the Fourier-slice identity and two-dimensional polar integration write \(U(x)=\frac{1}{4\pi}\int_{\mathbb S^1} (|D|g_v)(v\cdot x)\,d\theta\). This follows first against smooth test functions by their rapidly decreasing Fourier transforms, with the factor \(1/2\) from parametrizing polar radii by all \(r\in\mathbb R\) and directions by the full circle. The one-dimensional operator \(|D|\) is the Hilbert transform composed with differentiation, whose action on \(\mathbf 1_{[-H,H]}\) is
\[
 \frac1\pi\left(\operatorname{pv}\frac1{t+H}
                         -\operatorname{pv}\frac1{t-H}\right).
\]
Evenness of \(h_\pm,b\) lets the two terms contribute equally under \(v\mapsto -v\), giving (4). In each direction the real-regularized kernels of §2 tend to these principal values as distributions; this also holds after angular integration, as is seen by integrating a test function in coordinates \(v\cdot x\) and its perpendicular, with uniformly bounded test derivatives on the compact set of directions. The \(L^1_{\rm loc}\) statement of §2 therefore shows that \(U\) is an integrable signed density \(u\) with the already established compact support \(K_+\). Its total mass is one by (1).

For any \(x\in\operatorname{int}K_+\), the outer term of (4) is bounded below by a uniform positive constant independent of \(x\) and of small \(\epsilon\): \(b(v)\) is uniformly bounded above and \(0<h_+(v)-v\cdot x\le 2\max_v h_+(v)\). On \(K_+\setminus K_-\), the absolute value of the inner term tends uniformly to zero as \(\epsilon\to0\). Indeed, otherwise choose a countersequence of points (in a fixed bounded disk) converging to a point exterior to or on the boundary of the radius \(R-1\) disk. By the joint exterior continuity of §2, the limit is the corresponding circular exterior value, zero. It follows that for all sufficiently small \(\epsilon\), \(u>0\) throughout \(\operatorname{int}K_+\setminus K_-\).

Add the integrable nonnegative density
\[
 \rho(x)=\mathbf 1_{K_-}(x)\bigl(1+\max(0,-u(x))\bigr)
\]
and normalize. The new probability density \((u+\rho)/(1+\int\rho)\) is positive almost everywhere on \(K_+\), so the support is all \(K_+\). Every properly intersecting width-\(2R\) plank contains \(K_-\) by (2). Its probability is exactly
\[
 \frac{1/2+\int\rho}{1+\int\rho}\in(0,1).
\]
All planar lines have zero mass for these densities, so the claim is independent of open or closed edge convention. Choose \(\epsilon\ne0\) sufficiently small. Then \(h_+\) is nonconstant and \(K_+\) is a nondisk (it is origin-symmetric). Every width of \(K_+\) is \(2(R+b(v))>2R\). This proves the theorem.

## Scope and prior

[Ghomi, Howard and Lai (2026)](https://arxiv.org/abs/2610.06261) settle a separate rigidity result for **surface area measure on a convex surface in three dimensions**. They do not claim arbitrary planar densities are rigid. The 2017 question proposes arbitrary planar plank invariance as a sufficient route to that surface-area theorem by projection; the counterexample here rules out that route, without contradicting the theorem. It also does not concern the relative-width condition for all widths in [Gardner's work linked in the original question](https://mathoverflow.net/questions/283370/plank-invariant-measures-on-convex-bodies). No full-support counterexample of this type was found in a targeted search. An earlier [common-core Dirac answer](https://lefttosolve.com/p/mo-283370) exploits the fact that, if support is not required, merely placing a probability in the common core for a wide enough plank can make all masses one; the construction above instead has full support, absolute continuity and a strictly nontrivial common mass.
