# The sharp planar p-Pólya lower bound and torsion efficiency

Research draft, December 18, 2026. The [separate upper theorem](p-polya-sharp-strip-upper.md) proves the strip upper bound in all dimensions. Here the lower bound is planar; no all-dimensional lower bound is claimed.

Let \(1<p<\infty\), \(q=p/(p-1)\), and \(F\) be an even norm on \(\mathbb R^2\). Use
\[
 \lambda=\inf_{0\ne v\in W^{1,p}_0(\Omega)}
       \frac{\int_\Omega F(Dv)^p}{\int_\Omega |v|^p},\quad
 T=\left(\sup_{0\ne v\in W^{1,p}_0(\Omega)}
       \frac{(\int_\Omega |v|)^p}{\int_\Omega F(Dv)^p}\right)^{1/(p-1)},\quad
 L_p=\left(\frac{\pi(p-1)^{1/p}}{p\sin(\pi/p)}\right)^p .
\]
Thus \(L_p\) is the first Neumann–Dirichlet eigenvalue on a unit interval. If \(F\) is smooth and elliptic off zero, let \(u\) be its torsion solution, \(T=\int u\), and set \(M=\max u\).

**Theorem.** Every bounded open convex planar domain \(\Omega\) of positive area satisfies
\[
 \lambda(T/|\Omega|)^{p-1}\ge
          L_p\left(\frac{2}{(q+1)(q+2)}\right)^{p-1}.                        \tag{L}
\]
For smooth elliptic \(F\) the sharp efficiency inequality is
\[
              \frac{T}{|\Omega|M}\ge\frac{2q}{(q+1)(q+2)}.                 \tag{E}
\]
For each fixed \(F\) the infimum in (L) is approached by a collapsing triangular domain sent to the thinnest direction of the norm, and the same examples prove sharpness of (E) when defined as above.

For \(F=|\cdot|\), (L) is exactly the planar lower clause of [Briani–Buttazzo–Prinari, 2022 §7 Problem 3 and Theorem 4.4](https://link.springer.com/article/10.1007/s00526-021-02129-9#Sec7); their \(T_p\) equals \(T^{p-1}\) here. Together with the upper theorem this gives both planar endpoints for every finite \(p\). [Briani–Bucur, *Calc. Var.* 2023, Remark 5.2](https://arxiv.org/pdf/2301.09319#page=20) explicitly leave the exact lower \(p\)-efficiency open. [Della Pietra–Gavitone–Guarino Lo Bianco 2018, Theorem 4.2](https://arxiv.org/pdf/1705.03330#page=10) give the earlier lower \(q/(2^{q-1}(q+2))\) on the plane, and the sharp upper mean-to-max \(q/(q+1)\), which is not what is proved here. [Deng 2026, Theorems 1.2–1.3](https://arxiv.org/html/2609.13221v1#S1) already gives both (L) and (E) for the classical Euclidean \(p=2\); we build on his Airy-stress mechanism rather than claim that result as new. The nonsymmetric stress, arbitrary-\(p\) inverse-slope inequality, and treatment of possible critical and slice-maximizer plateaux allow nonlinear, genuinely anisotropic operators. Current targeted searches did not find the exact extension, which remains subject to independent review.

## 1. A directional profile inequality for general \(p\)

Suppose \(v:[0,l]\to[0,M]\) is continuous, \(v(0)=0,v(l)=M\), nondecreasing, and \(v^{1/q}\) is concave. For a constant \(b>0\), assume
\[
              b^p |v'|^p\le q(M-v)\quad\text{a.e. on }(0,l).
\]
Then
\[
        \int_0^l (p v-b^p|v'|^p)\,dx\ \ge\ \frac{p}{q+1} M l.             \tag{1}
\]
A terminal positive-length plateau \(v=M\) contributes \(pM\) per unit length, more than required, so remove it initially. The normalized profile \(z=(v/M)^{1/q}\) is now strictly increasing from zero to one; a flat segment below the maximum would contradict concavity and the subsequent rise. Its inverse in the normalized horizontal coordinate \(x/(bM^{1/q})\) is continuous convex on \([0,1]\), absolutely continuous there, and has a.e. derivative \(a(z)\) with a nondecreasing representative. For locally interior \(z\), the inverse derivative formula follows by the nonzero slope of the concave increasing function away from its terminal endpoint. Since \(q(p-1)=p\), the obstacle is
\[
        a(z)^p\ge q^{p-1}\frac{z^q}{1-z^q}.                                 \tag{2}
\]
After removing the common positive normalization factor, the difference in (1) is
\[
              \int_0^1\left[\left(pz^q-\frac p{q+1}\right)a(z)
                             -q^p z^q a(z)^{1-p}\right]\,dz .
\]
Define \(Q(s)=|\{z\in(0,1):a(z)<s\}|\). This is the length of an initial interval, with strict or non-strict inequality equivalent for a.e. \(s\). The first coefficient has zero integral. Layer cake therefore gives its contribution as
\(p/(q+1)\int_0^\infty Q(s)(1-Q(s)^q)\,ds\). The second contribution has absolute value
\[
       \frac{q^p(p-1)}{q+1}\int_0^\infty Q(s)^{q+1}s^{-p}\,ds,
\]
since \(a^{1-p}=(p-1)\int_a^\infty s^{-p}ds\). These operations are justified by \(\int a<\infty\) and (2), which make both original terms integrable. Using \(q^p(p-1)=p q^{p-1}\), the difference is
\[
     \frac p{q+1}\int_0^\infty
          Q(s)\left[1-\left(1+q^{p-1}s^{-p}\right)Q(s)^q\right]ds\ \ge0
\]
by the pointwise consequence of (2), namely
\(Q(s)^q\le s^p/(s^p+q^{p-1})\). This proves (1), including the removed plateau.

## 2. A planar traction potential even with a nonsymmetric stress

Work initially on a smooth strictly convex \(\Omega\) with smooth elliptic \(F\). The positive solution \(u\) minimizes \(p^{-1}\int F(Du)^p-\int u\) with zero trace. It is \(C^{1,\alpha}(\bar\Omega)\), smooth on \(\{Du\ne0\}\) and near the boundary by the Hopf lemma; see [Lieberman 1988](https://doi.org/10.1016/0362-546X(88)90053-3) and [Mosconi–Riey–Squassina 2024, §5 Step 1 and Theorem 1.1](https://arxiv.org/pdf/2308.05069#page=22). The latter theorem also gives concavity of \(u^{1/q}\) for the constant reaction. The anisotropic Payne gradient estimate in [Della Pietra–di Blasio–Gavitone 2020, Theorem 4.2](https://doi.org/10.1515/anona-2017-0281) gives
\[
                          F(Du)^p\le q(M-u).                                \tag{3}
\]
Its curvature hypothesis holds: on a convex boundary the Euclidean second fundamental form is nonnegative and the anisotropic mean curvature pairs it with the nonnegative tangential Hessian of \(F\). The source uses \(F\in C^{3,\alpha}\) off zero and positive definite \(D^2F^p\), both satisfied.

Write \(A_F(\xi)=F(\xi)^{p-1}DF(\xi)\) for \(\xi\ne0\) and \(A_F(0)=0\). The (possibly nonsymmetric) stress
\[
                   \Sigma=(F(Du)^p-pu)I-p\,Du\otimes A_F(Du)
\]
is continuous, and has zero distributional row divergence. Indeed compare \(u\) to its pullback by the inverse of \(x\mapsto x+\varepsilon V(x)\) for a compactly supported smooth vector field \(V\), and differentiate the minimized energy after changing variables. This gives \(\int\Sigma:DV=0\). The argument requires only the differentiability of \(F^p\) at the origin (its derivative is zero); no differentiation of \(Du\) at its critical points is used.

Let \(J\) be counterclockwise rotation by \(\pi/2\). The rows of \(\Sigma J\) are closed one-forms by the divergence identity, so on the simply connected domain there is a map \(X\) with matrix derivative
\[
                              DX=J\Sigma J .
\]
One may mollify the continuous closed forms on inner convex exhaustions and integrate along straight segments from a common interior basepoint; the primitives converge locally in \(C^1\), and compatibility gives the claimed map. The bounded continuous derivative extends to the closure, as does the Lipschitz primitive by convexity. Along a smooth boundary arc the derivative identity holds by taking inner parallel arcs, or directly by the fundamental theorem on segments in the closure (approximate the segment from inside).

If \(n\) is the external normal, \(t=Jn\) its positive tangent, and \(g=|Du|>0\) at the boundary, then the traction is \(\Sigma n=-(p-1)F(Du)^p n\): use \(Du=-gn\) and \(Du\cdot A_F(Du)=F(Du)^p\). Hence
\[
                           DX\,t=(p-1)F(Du)^p t.                            \tag{4}
\]
It follows that \(X(\partial\Omega)\) is the positively oriented boundary of a strictly convex body \(K\), with the same outer normal at corresponding points and surface-area measure \((n)_\#((p-1)F(Du)^p ds)\). To justify this directly, the image is a closed regular curve by (4); tangent direction traverses the original strictly monotone circle once. For each normal direction its linear support function along the image increases on one connected open semicircle of tangent angles and decreases on the other, with a unique maximizing image point. Each image point is thus exposed in the convex hull of the image, and the boundary is exhausted because every support line has exactly that one maximizing point. Distinct image points at distinct parameters cannot coincide (the appropriate supporting functional has a strict unique maximum). The image has nonzero area since its tangent directions cover the full circle. The arc-length transformation in (4) gives the asserted measure. This argument does not require \(X\) itself to be a gradient.

## 3. Directional support containment

Fix \(e\) a Euclidean unit direction and use coordinates \((x,y)\) along \(e,Je\). The projection of \(\Omega\) is \((l_-,l_+)\). Put \(v(x)=\max_y u(x,y)\). The hypograph of \(v^{1/q}\) is the projection of the convex hypograph of \(u^{1/q}\), so \(v^{1/q}\) is concave, and \(v\) is locally Lipschitz. Strict convexity of \(\Omega\) gives unique support endpoints; hence any choice of fiber maximizers approaches those respective endpoints as \(x\to l_\pm\), and \(v(l_\pm)=0\).

Write \(z(x)=X(x,y(x))\cdot e\) where \(y(x)\) is any fiber maximizer. It is independent of the choice: the maximizer set in a fiber is an interval, and \(\partial_y(X\cdot e)=\Sigma_{yx}=-p u_y(A_F(Du))_x\) vanishes there. More precisely, since the coefficient \(A_F(Du)\) is bounded, and \(u\) is unimodal along each fiber, for every point in that fiber
\[
                        |X(x,y)\cdot e-z(x)|\le C(v(x)-u(x,y)).
\]
On compact subintervals of \((l_-,l_+)\), all fiber maximizers stay in a compact subset of \(\Omega\), by positivity and continuity of \(v\) and the zero boundary trace. One can therefore compare neighboring fibers at a fixed maximizer \(y(x)\); the bound just proved and bounded horizontal derivatives show \(z\) is locally Lipschitz. At an \(x\) where \(v\) is differentiable, every chosen maximizing point satisfies \(u_y=0\) and \(u_x=v'(x)\): compare \(v(x+h)\) to \(u(x+h,y(x))\) for both signs of \(h\). The vertical correction to differentiating \(z\) is then \(o(|h|)\) by the displayed comparison. Thus a.e.
\[
 z'(x)=\partial_x(X\cdot e)(x,y(x))=-\Sigma_{yy}(x,y(x))
        =p v(x)-F(e)^p|v'(x)|^p .
\]
In addition (3) bounds \(F(e)^p|v'|^p\le q(M-v)\), so \(z'\) is uniformly bounded and \(z\) has the endpoint values from \(X\) at the support points of \(\Omega\).

Fix any maximum point \(x_0\in\Omega\) of \(u\) and put \(X_0=X(x_0)\). At the projected coordinate \(x_0\cdot e\), \(z=X_0\cdot e\). The two flanks of \(v\), oriented from the respective endpoints toward this maximum, satisfy (1) with \(b=F(e)\), with plateau allowed. Integrate the identity for \(z'\) on each flank. By (4) the endpoints of \(z\) are the respective support extrema of \(K\). The resulting support function inequalities for all \(e\) give
\[
                   K-X_0\supset \frac p{q+1} M(\bar\Omega-x_0).             \tag{5}
\]

## 4. Mean-to-max, spectral consequence, and sharpness

By divergence of the stress, tested against the position vector after taking a smooth inner exhaustion, its boundary normal moment is the integral of its trace. The divergence theorem is valid here without derivatives at the critical set: apply the rowwise distributional identity to interior mollifications on each inner domain, then use uniform convergence of the continuous stress on that inner domain, and finally take the parallel domains to the boundary. Since \(\int F(Du)^p=\int u=T\) by the weak equation, in dimension two this gives
\[
   \int_{\partial\Omega} (x\cdot n)(p-1)F(Du)^p\,ds=(3p-2)T .
\]
Using the boundary measure of \(K\) and \(x\cdot n=h_\Omega(n)\), the left side is \(2V(K,\bar\Omega)\), where \(V\) is planar mixed area. Translation invariance and (5) imply
\[
         (3p-2)T\ge 2\frac p{q+1}M|\Omega|,
         \qquad
         \frac{2p}{(3p-2)(q+1)}=\frac{2q}{(q+1)(q+2)}.
\]
This proves (E). The independent sharp spectral-to-maximum inequality of [Della Pietra–di Blasio–Gavitone 2020, Theorem 5.3](https://doi.org/10.1515/anona-2017-0281) for nonnegative anisotropic boundary mean curvature says
\(\lambda M^{p-1}\ge L_p/q^{p-1}\). Multiply by (E) to power \(p-1\) to obtain (L). No new claim is made for that known separate spectral-to-maximum inequality.

For general bounded convex domains first approximate from outside by smooth strictly convex ones, squeezed between \(\Omega\) and \((1+\varepsilon)\Omega\) about an interior origin. Torsion comparison, scaling \(M\mapsto s^q M\), \(T\mapsto s^{q+2}T\), eigenvalue monotonicity and scaling, and area convergence pass both inequalities to the limit for smooth elliptic \(F\). For arbitrary even norms, only (L) is asserted; smooth-elliptic norm approximation and multiplicative comparability of the two variational quotients, as in the upper theorem, suffice.

The rescaled collapsing triangular example and all normalization details are in [the upper manuscript, §3](p-polya-sharp-strip-upper.md). For \(h(x)=1-2|x-1/2|\), the limiting planar product is \(L_p[2/((q+1)(q+2))]^{p-1}\); the rescaled variational minimizer is the one-dimensional \(p\)-torsion on each vertical interval and its maximum tends to the full-height interval maximum by a strip comparison and \(L^p\) convergence. The ratio of the mean to the maximum therefore tends to \(2q/((q+1)(q+2))\). This proves both constants are optimal without assuming any higher-dimensional Airy potential.
