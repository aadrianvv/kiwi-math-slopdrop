# Fredholm radius from local signed solid-angle chains

Research manuscript. Independently checked internally; not externally refereed.

The formula in §§1–3 is an alternative presentation of the [earlier signed-ray-chain result](../analysis/mazya-fredholm-radius-signed-ray-chains.md). The density-balanced cone with nonzero essential spectrum in §4 is the distinct addition.

## 1. Scope and geometric formula

Let \(D\subset\mathbb R^n\), \(n\ge2\), be a bounded domain in the classical finite uniform cyclic-variation class of Král and Burago–Maz'ya, and put \(X=\partial D\). At \(x\in X\), the cyclic variation is the spherical integral of the number of measure-theoretic crossings of \(D\) along rays from \(x\) at positive radius. The condition is that this number integrated in direction is bounded uniformly in \(x\). Equivalently one can require the uniform bound near the diagonal in the original setting, using [Král 1966, Proposition 2](https://dml.cz/bitstream/handle/10338.dmlcz/105081/CommentatMathUnivCarol_007-1966-4_7.pdf#page=6). Write \(d(x)\) for the \(n\)-dimensional density of \(D\) at \(x\); it exists under this hypothesis.

Normalize the surface measure on \(S^{n-1}\) to probability. For Borel \(A\subset X\) let \(\kappa_x(A)\) be the spherical average of the number of exits from \(D\) into its complement minus the number of entries into \(D\), at the positive-radius hits in \(A\). This is a signed measure. Set
\[
  \mu_x=(1-2d(x))\delta_x+2\kappa_x,\qquad
  \mu_x^{[1]}=\mu_x,\qquad
  \mu_x^{[m+1]}(A)=\int_X \mu_y^{[m]}(A)\,\mu_x(dy).
  \tag{1}
\]
Thus one retains signs through all the successive angular integrations, then takes the variation of the **endpoint** measure, not the sum of absolute weights of individual chains. Let \(I_X\) be the set of isolated points of \(X\). The formula for the normalized harmonic double layer \(L\) is
\[
 \boxed{\displaystyle
  \mathcal R(L)^{-1}
   =\inf_{m\ge1}\left[
       \inf_{F\subset I_X,\ |F|<\infty}
       \lim_{\delta\downarrow0}
       \sup_{x\in X\setminus F}
          |\mu_x^{[m]}|\bigl(X\cap B_\delta(x)\bigr)
                 \right]^{1/m}.}
 \tag{2}
\]
The convention is \(1/\infty=0\), and the supremum over an empty set of rows is zero. The finite exceptional sets can be omitted if \(X\) has no isolated points. This also gives a finite-step criterion for \(\mathcal R(L)>R_0\) for any \(R_0>0\): some \(m\), \(\delta>0\), and finite isolated \(F\) make the displayed variation supremum strictly smaller than \(R_0^{-m}\). All quantities in the criterion are ray crossings and Euclidean density, without renorming \(C(X)\) or optimizing over compact operators.

**Exact source and convention.** [Maz'ya, *IEOT* 90:25 (2018), §4.3, Problem 16](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=11) asks for a geometrical representation of the largest centered disk of parameters for which \(I+\lambda L\) is Fredholm on \(C(\partial D)\). This radius is \(1/r_{\rm ess}(L)\) by Atkinson and the spectrum in the Calkin algebra. The usual normalization is twice the double layer with the smooth-boundary jump canceled; reversing its sign leaves this radius unchanged. Some older sources call \(1/\|L\|_{\rm ess}\) the “Fredholm radius” instead. In particular [Král 1966, Theorem 3, p. 492](https://dml.cz/bitstream/handle/10338.dmlcz/105081/CommentatMathUnivCarol_007-1966-4_7.pdf#page=9) and [Medková 1990, pp. 147–148 and §2](https://dml.cz/bitstream/handle/10338.dmlcz/108370/CasPestMat_115-1990-2_5.pdf#page=2) explicitly use this latter convention; the one-step case of our norm formula is classical. [Netuka 1975, Theorem (4)](https://dml.cz/bitstream/handle/10338.dmlcz/117891/CasPestMat_100-1975-4_7.pdf#page=4) gives the convex solid-angle expression under that norm convention. Formula (2) is instead a multistep signed-geometric representation of the actual disk radius. It asserts no general one-step identity. The example in §4 shows that mere density at each point is insufficient even for one smooth-link conical point, without edges.

## 2. A localized essential-norm identity for all powers

Here is the kernel lemma behind (2). Let \(X\) be a compact metric space and \(T\) a bounded operator on \(C(X;\mathbb C)\) represented by its row measures \(\nu_x\). Assume \(\nu_x\) has no atom at any \(y\ne x\), and every continuous kernel cutoff supported a positive distance from the diagonal induces a compact operator when multiplied into the row kernel. Then
\[
 \|T\|_{\rm ess}=
 \inf_{\substack{F\subset I_X\\ |F|<\infty}}
       \lim_{\delta\downarrow0}\sup_{x\notin F}|\nu_x|(B_\delta(x)).
 \tag{3}
\]
The same two hypotheses hold for every positive integer power of \(T\).

For the upper bound in (3), subtract the compact operator obtained by multiplying the row kernel by a continuous cutoff equal to one at distance at least \(\delta\) and zero near the diagonal. Remove its remaining rows in \(F\), a finite-rank change because each of these points is isolated. The norm of the remaining operator is at most the variation supremum in (3).

For the lower bound, write \(b\) for the right side of (3); only \(b>0\) needs proof. The isolated points are at most countable. Exhaust them by increasing finite sets \(F_j\). Choose \(x_j\notin F_j\) and \(\delta_j\downarrow0\) with local variation at least \(b-o(1)\). After a subsequence \(x_j\to x_*\). If \(x_j\ne x_*\), then \(\nu_{x_j}(\{x_*\})=0\). By regularity of the measure, there exists \(f_j\in C(X)\), \(\|f_j\|_\infty\le1\), compactly supported in \(B_{\delta_j}(x_j)\setminus\{x_*\}\), with \(|\nu_{x_j}(f_j)|\) at least this local variation minus \(o(1)\). If instead \(x_j=x_*\) infinitely often, restrict to that subsequence. Then \(x_*\) is not isolated by the exhaustion. First select a continuous test compactly supported in \(B_{\delta_j}(x_*)\) realizing \(|\nu_{x_*}|\) there up to \(o(1)\). Transfer its value up to \(o(1)\) to a nearby \(y_j\ne x_*\) by weak-* continuity of the rows (which follows from \(T:C(X)\to C(X)\)). Since \(\nu_{y_j}(\{x_*\})=0\), cutting the test off in a sufficiently small neighborhood of \(x_*\) costs only \(o(1)\), again by regularity. In either case the bounded \(f_j\) converge pointwise to zero, so are weakly null by integration against every finite measure. Every compact operator sends them to zero in norm, while \(\liminf\|Tf_j\|_\infty\ge b\). This proves (3).

The row of \(T^m\) is the \(m\)-step iterated row measure. Each Borel evaluation is measurable by the bounded-measurable monotone class argument from weak-* continuity, and the total variations are uniformly bounded at every fixed step. Induction gives no atoms off the diagonal: at step \(m+1\) the only possible contribution to the atom at \(z\) is the mass of the first row at \(y=z\). To check compactness after an off-diagonal cutoff supported at distance at least \(\delta>0\), let \(T_\epsilon\) be a near-diagonal continuous cutoff of \(T\) supported at distance at most \(\epsilon\), equal to one in a smaller neighborhood. Then \(T-T_\epsilon\) is compact; \(T^m-T_\epsilon^m\) is compact by the telescoping product identity and the ideal property. As a row kernel \(T_\epsilon^m\) is supported at distance at most \(m\epsilon\), by the triangle inequality on chains. Choose \(m\epsilon<\delta\) so the given cutoff kills it. Multiplying a compact row kernel by a continuous function of both variables preserves compactness: uniformly approximate that function on \(X\times X\) by finite sums of products by Stone–Weierstrass, for which the new operators are left and right multiplication of the compact operator by bounded continuous multipliers. The uniform row variation controls the approximation error in operator norm. This proves the power claim, which is needed in addition to Gelfand's formula.

## 3. The geometric double layer meets the hypotheses

In the bounded-variation class, Král's [Propositions 2–4 and Theorem 2, pp. 489–491](https://dml.cz/bitstream/handle/10338.dmlcz/105081/CommentatMathUnivCarol_007-1966-4_7.pdf#page=6) give a finite-perimeter description, the geometric density, and the continuous signed-measure representation of the normalized double layer. With the outward normal \(\nu_y\) and the interior trace convention, the off-diagonal row is twice the measure
\[
 \kappa_x(dy)=
 \frac{(y-x)\cdot \nu_y}{|S^{n-1}|\,|y-x|^n}\,
           d\mathcal H^{n-1}(y)\big|_{\partial^*D},\qquad y\ne x .
 \tag{4}
\]
Equivalently this is the signed angular crossing formula in §1, by the radial area formula: the sign of \((y-x)\cdot\nu_y\) is positive at exits. The density \(d(x)\) is the total signed angular mass, by the initial occupancy of the ray (or the flux identity). For this sign convention the interior trace is \((1-d(x))f(x)+\int f(y)\kappa_x(dy)\), so subtracting the smooth jump after doubling gives exactly (1). Continuity on \(X\) can also be read directly from \(Lf(x)=f(x)+2\int (f(y)-f(x))\kappa_x(dy)\): the near-diagonal difference is uniformly small by the uniform row variation and uniform continuity of \(f\); the separated part has the finite-perimeter continuous kernel away from \(y=x\). This works even at any isolated boundary point with its specified diagonal atom. Using the exterior-normal convention instead changes the normalized operator by an overall sign if one takes the complementary interior trace. The formulas for the radius and variation are sign invariant.

The off-diagonal measures (4) are diffuse and every continuous separated cutoff gives compactness by dominated convergence for the rows in total variation: the surface measure in (4) is finite, the denominator is separated from zero on the cutoff support, and the density there is pointwise continuous in \(x\). Hence (3) applies to \(L\) and all its powers. The row measures of \(L^m\) are exactly (1). Gelfand's formula in the Calkin algebra gives \(r_{\rm ess}(L)=\inf_m\|L^m\|_{\rm ess}^{1/m}\); this proves (2). For example the diagonal atom alone implies \(r_{\rm ess}(L)\ge |1-2d(x)|\) at each nonisolated boundary point. In the convex case this agrees with the known one-step upper norm expression, but the next example shows why it need not suffice.

## 4. Balanced smooth-link cone with nonzero essential spectrum

There are bounded Lipschitz \(D\subset\mathbb R^3\) of density \(1/2\) at **every** boundary point, with \(r_{\rm ess}(L)>0\). Construct \(D\) locally below
\[
 z=\epsilon r f(t),\qquad f(t)=\cos(3t),\quad (x,y)=r(\cos t,\sin t),
 \tag{5}
\]
near the origin. For a bounded realization, take the unit ball centered at \((0,0,-1)\). Replace its upper graph \(z=g_0(r)=-1+\sqrt{1-r^2}\) for \(r<1/2\) by \(g_0(r)+\chi(r)(\epsilon r f(t)-g_0(r))\), where \(\chi=1\) near zero and is supported in \(r<1/2\). For \(\epsilon\) small this is above the original lower graph and agrees smoothly with the ball outside the patch. The only nonsmooth point is the origin, whose density is \(1/2\) because antipodal reflection interchanges the two sides of (5). The graph is Lipschitz, and the signed-ray variation here is uniformly finite, as also follows from the absolute cone-kernel bound below and the smooth, separated remainder.

Let \(e_t=(\cos t,\sin t)\), and write the cone points as \(r u_\epsilon(t)\), \(u_\epsilon(t)=(e_t,\epsilon f(t))\). Its outward normal area vector is \(r' (u_\epsilon(s)\times u'_\epsilon(s))\,dr'\,ds\) at \(r' u_\epsilon(s)\); the cross product has components \((-\epsilon[f(s)e_s+f'(s)e_s^\perp],1)\). Put \(v=\log(r'/r)\), \(q=e^v\), and \(h=t-s\). Then the **doubled** operator (4) on the infinite cone away from the vertex has a translation-invariant kernel in \(\log r\), acting by angular operators \(K^\epsilon_v\) with kernel in \(ds\)
\[
 -\frac{\epsilon}{2\pi}
 \frac{q^2 A(t,s)}
 {\bigl(|qe_s-e_t|^2+\epsilon^2(qf(s)-f(t))^2\bigr)^{3/2}},\qquad
 A(t,s)=f(t)-f(s)\cos h-f'(s)\sin h .
 \tag{6}
\]
There are no diagonal jump atoms on the smooth part. The numerator obeys \(|A(t,s)|\le C(1-\cos h)\) since it has a second-order zero at \(h=0\). Also \(|qf(s)-f(t)|\le C|qe_s-e_t|\) by Lipschitzness on the whole plane of the degree-one extension \(r f(t)\). Hence \(\int_\mathbb R\|K^\epsilon_v\|_{C\to C}\,dv=O(|\epsilon|)\): dominate the integral in \(s\) by the translation-invariant bound just given and use
\[
 \int_0^\infty \frac{q\,dq}{(1+q^2-2q\cos h)^{3/2}}
       =\frac{1}{1-\cos h}\qquad (h\ne0 \bmod 2\pi).
\]
This identity follows by shifting \(q\) by \(\cos h\) and integrating the two terms separately, and includes \(h=\pi\) by a limit or direct integration.

The angular kernel need only be defined for \(v\ne0\); the value at the single null parameter \(v=0\) is immaterial. Define the zero log-frequency angular operator \(M_\epsilon=\int_\mathbb R K_v^\epsilon\,dv\) on \(C(S^1)\). It is compact: truncate away from \(v=0\) and infinity, where the angular kernels are continuous, then use the integrable operator-norm majorant to remove the truncations. The same majorant and the relative denominator comparison in (6) give convergence in operator norm
\[
 \epsilon^{-1}M_\epsilon=B+O(\epsilon^2),\qquad
 (Bg)(t)=-\int_0^{2\pi}\frac{A(t,s)}{1-\cos(t-s)}g(s)\frac{ds}{2\pi}.
\]
For the branch \(f(t)=e^{3it}\), the quotient in this formula before its minus sign is \(-2e^{3is}(1+e^{i(t-s)})^2\), by the elementary Laurent-polynomial division; for \(e^{-3it}\) use conjugacy. For \(f(t)=\cos3t\) take their half sum. Thus \(B\) has finite rank, and on the span of \(e^{-it}\) and \(e^{2it}\) it sends \(e^{-it}\) to \(e^{2it}\) and \(e^{2it}\) to \(2e^{-it}\). In particular \(\sqrt2\) is an isolated nonzero eigenvalue. Norm convergence and the Riesz spectral projection around it give an eigenvalue \(\zeta_\epsilon\) of \(M_\epsilon\) with \(\zeta_\epsilon/\epsilon\to\sqrt2\) as \(\epsilon\to0\) through nonzero reals (one may choose any eigenvalue in the small isolated cluster).

Finally let \(g_\epsilon\) be a continuous angular eigenfunction of norm one. Choose a smooth scalar bump \(\eta\) of norm one supported in \((-1,1)\). On the conical patch take \(F_j(r,t)=\eta((\log r+j^2)/j)g_\epsilon(t)\), extending by zero elsewhere. For all sufficiently large \(j\) this is continuous on \(X\), supported inside the patch away from zero, has norm one, and converges pointwise to zero and hence weakly to zero. For \(x\) in a fixed smaller conical patch, its layer integral is exactly the infinite cone integral against this test, which is zero at any source outside that patch for large \(j\). Formula (6) and the eigen-equation show \(\|(L-\zeta_\epsilon)F_j\|_\infty\) there is bounded by
\[
 \int_\mathbb R\|K_v^\epsilon\|
           \min\{2,\|\eta'\|_\infty |v|/j\}\,dv\ \longrightarrow\ 0 .
\]
At the apex both terms are zero (the off-diagonal cone numerator there vanishes). Outside the smaller conical patch the source support shrinks to the origin while remaining a positive distance from observation points; its surface area tends to zero, so the residual there goes uniformly to zero as well. A Fredholm operator cannot have this weakly null norm-one singular sequence, by applying a left inverse modulo compact operators. Thus \(\zeta_\epsilon\in\sigma_{\rm ess}(L)\). The known smooth-link cone localization and Mellin context includes Grachev–Maz'ya for solvability, and [Helsing–Perfekt, J. Math. Pures Appl. 2018](https://www.sciencedirect.com/science/article/pii/S0021782417301630) for rotationally symmetric cones on energy/\(L^2\) spaces; no exact density-balanced smooth-link example on \(C(X)\) was found in the targeted primary search. We only use the elementary zero-frequency angular calculation and its singular sequence, not a full Mellin-spectrum classification.
