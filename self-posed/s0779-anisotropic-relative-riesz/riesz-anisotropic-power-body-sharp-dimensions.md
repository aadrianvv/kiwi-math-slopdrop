# Sharp relative maximal \(L^p\) range for all rotational power truncations

Private extension of the planar sharp companion; no additional result count. On \(\mathbb R^d=\mathbb R\times\mathbb R^N\), \(N=d-1\ge1\), let \(K_{m,d}=\{(x,y):x^m+|y|^2\le1\}\) with even \(m\ge4\), and put \(\alpha=3/m\). For \(1<p<\infty\), with \(R_1\) the first Riesz transform and \(T_{rK_{m,d}}\) its hard truncation at this dilated body,
\[
 \left\|\sup_{r>0}|T_{rK_{m,d}} f|\right\|_{L^p(\mathbb R^d)}
 \le C\|R_1 f\|_{L^p(\mathbb R^d)}
 \quad\Longleftrightarrow\quad
 p>\frac{N}{N-1+\alpha}.
\]
This covers every \(d\ge2\), and specializes to \(p>m/3\) when \(N=1\). The factorization, fixed-shape bounds, and reduction of finite maxima to multipliers off the Fourier origin are those in *Rigidity and a smooth obstruction for relative Riesz truncations*. The upper proof uses the classical spherical maximal theorem of Stein in dimension \(N\ge3\) and Bourgain in dimension \(N=2\), only in its standard strong \(L^q\) range \(q>N/(N-1)\). In dimension one the endpoint used instead is the elementary supremum bound.

## 1. Sharp sufficiency by thick-shell averaging

Write \(P=c_d|(x,y)|^{-(d-1)}\) for \(\widehat P=|\xi|^{-1}\), \(F\) for the clipped vertical primitive, and \(G=P-F\). Near the projected rim \(t=1-|y|=0^+\), the vertical half-height \(a=(1-|y|^2)^{1/m}\) is comparable to \(t^{1/m}\). Inside \(K_{m,d}\), write \(G=p(x^2,y)-p(a(y)^2,y)\) with \(p\) the smooth potential as a function of squared first coordinate (the argument is away from the origin at the rim). Thus \(G=O(a^2)\) and its first derivatives are \(O(t^{2/m-1})\), using \(a\nabla a=O(t^{2/m-1})\). The traces of \(G\) on either side of \(\partial K_{m,d}\) agree (they are zero there), so there are no distributional surface atoms in these derivatives.

Split \(G\) near the projected rim by a smooth dyadic partition in \(t\) with support \(t\asymp\delta_\ell=2^{-\ell}\) and derivative \(O(\delta_\ell^{-1})\). Each derivative kernel of a dyadic piece is bounded by \(C\delta_\ell^{2/m-1}\) in absolute value, supported in
\[
 \{|x|\le C\delta_\ell^{1/m},\ \big||y|-1\big|\le C\delta_\ell\}.
\]
It has \(L^1\) norm \(O(\delta_\ell^\alpha)\), shared by all derivatives. For \(\mu=(-\Delta)^{1/2}F\) use a Poisson reference and the identity \((-\Delta)^{1/2}=\sum_j R_j\partial_j\), with the Riesz factors moved onto the input. As in the planar proof, the non-rim derivative remainder after subtracting the reference is bounded, and at infinity decays with an integrable radial majorant, so contributes a bounded maximal operator. The sum of the derivative kernels converges absolutely in \(L^1\) before their Riesz factors. All statements are initially on Schwartz inputs and finite lists of dilations.

For \(0<\delta\ll1\), let \(M_\delta\) be the positive maximal operator over centered thick spherical means on \(\mathbb R^N\), of radii \(r>0\) and relative thickness \(C\delta\). The absolute convolution of the dilated derivative kernel from a single rim piece is bounded by
\[
 C\delta_\ell^\alpha M_x[M_{\delta_\ell}h] (x,y)
\]
uniformly in the dilation, since the horizontal interval is centered and one can take the supremum over the shell radii before horizontally averaging. Here \(h\) is a relevant \(R_j\) of the input, and \(M_x\) is the one-dimensional centered maximal operator.

Comparison with a centered ball gives weak \((1,1)\) norm \(O(\delta^{-1})\) for \(M_\delta\). For \(N\ge2\) the thick mean is an average of spherical means, so \(M_\delta\) has \(\delta\)-uniform strong \(L^{p_1}\) norm for \(p_1>N/(N-1)\), by Stein–Bourgain. Interpolation gives \(O(\delta^{-(1-\theta)})\) in \(L^p\) for \(1/p=(1-\theta)+\theta/p_1\). Whenever \(p>N/(N-1+\alpha)\) but \(p\le N/(N-1)\), one can choose \(p_1\) sufficiently near \(N/(N-1)\) from above so that \(1-\theta<\alpha\). If \(p>N/(N-1)\), use the uniform spherical estimate directly. When \(N=1\), use the elementary \(p_1=\infty\) bound so \(1-\theta=1/p\). The resulting \(\delta_\ell\)-bounds are summable, and the centered \(M_x\) is bounded by Fubini. This gives the asserted quotient maximal bound; pass to all dilations by continuity of the truncated integrals on Schwartz functions and density.

## 2. Matching necessity including the endpoint

If the relative maximal estimate holds, the fixed-shape quotient and density of the range of \(R_1\) imply the same bounded finite-maximal estimates on arbitrary inputs. Restrict the quotient multiplier to \(\xi_1=0\), now a frequency hyperplane of dimension \(N\). With \(S(y)=\int_{\mathbb R}G(x,y)\,dx\), the restricted multiplier is \(1-|\eta|\widehat S(\eta)\). The finite-family restriction follows by testing a slowly varying factor \(\phi(x/R)\) in the first coordinate and an \(N\)-dimensional test \(g\) with smooth frequency support on a compact annulus. After spatial rescaling and allowing \(R\to\infty\), the symbols converge with derivatives on the fixed supports; cancel the \(L^p\) norm of \(\phi\). This is the same restriction proof as in the main note, with one slow coordinate instead of all but one. Rational radii followed by monotone convergence then give the restricted maximal estimate on these tests.

The marginal \(S\) is radial, integrable, and supported in the unit \(N\)-ball. Uniformly as \(|y|\uparrow1\), expanding the potential in squared \(x\) gives
\[
 S(y)\sim \frac{2(d-1)c_d}{3}\,a(y)^3
       \sim b_d (1-|y|)^\alpha,\qquad b_d>0.
\]
Let \(g\) be a real radial Schwartz function on \(\mathbb R^N\) whose Fourier transform is radial, smooth, nonnegative, nonzero and compactly supported on an annulus. Put \(\psi_j=R_j^{(N)}g\), also Schwartz by that support choice. Write \(\bar\mu_r\) for the restricted quotient dilation. At \(y=Re\), \(r=R\), \(|e|=1\), integration by parts gives
\[
 (\bar\mu_R*g)(Re)=g(Re)-
 R^{1-N}\sum_{j=1}^N
  \int_{\mathbb R^N} S(e-\zeta/R)\,\partial_j\psi_j(\zeta)\,d\zeta.
\]
For fixed \(\zeta\), \(R^\alpha S(e-\zeta/R)\to b_d(e\cdot\zeta)_+^\alpha\). On \(|\zeta|\le\delta R\) it is bounded by \(C|\zeta|^\alpha\), using the radial boundary estimate and \(1-|e-\zeta/R|\le|\zeta|/R\); on \(|\zeta|>\delta R\) use \(L^1\) of \(S\) and rapid decay of the tests. Thus the scaled output \(R^{N-1+\alpha}(\bar\mu_R*g)(Re)\) has a limit. It is independent of \(e\) by radiality. Take \(e=e_1\) in the \(N\)-dimensional \(y\)-space. All the transverse derivative integrals vanish by integrating over the complementary variables. The remaining one, after integration by parts in the first coordinate, gives the limit
\[
 b_d\alpha\int_0^\infty v^{\alpha-1}(H w)(v)\,dv,\qquad
 w(v)=\int_{\mathbb R^{N-1}} g(v,z)\,dz .
\]
Here the marginal of \(R_1^{(N)}g\) is \(Hw\) by restricting its multiplier to the axis. The limit is positive: \(\widehat w\) is even, nonnegative, nonzero, and supported away from zero, and the sine integral
\(\int_0^\infty v^{\alpha-1}\sin(\lambda v)\,dv
=\Gamma(\alpha)\sin(\pi\alpha/2)\lambda^{-\alpha}\)
for \(\lambda>0,\ 0<\alpha<1\) applies by first using Abel damping and then taking its limit uniformly on the Fourier support. Thus the restricted supremum is bounded below by \(c|y|^{-(N-1+\alpha)}\) everywhere for large \(|y|\). This is not in \(L^p(\mathbb R^N)\) precisely for \(p(N-1+\alpha)\le N\), including logarithmic divergence at equality. Contradiction proves the lower direction.


The spherical maximal inputs used above are [Stein 1976](https://pmc.ncbi.nlm.nih.gov/articles/PMC430482/) and [Bourgain 1986](https://doi.org/10.1007/BF02792533); the estimates only use their strict exponent ranges.
