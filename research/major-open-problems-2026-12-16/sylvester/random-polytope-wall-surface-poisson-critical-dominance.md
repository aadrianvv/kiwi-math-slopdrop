# The two-point term really can dominate the Poisson critical pressure

For a uniform boundary sample on a three-dimensional polytope \(K\), write \(A=\mathcal H^2(\partial K)\), \(\theta_0=2/A\), and \(\Lambda_K\) for the integral two-wall ideal pressure in the normalization of the [positive-pressure theorem](random-polytope-wall-surface-mean-arbitrary-upper.md). The [critical endpoint theorem](random-polytope-wall-surface-poisson-critical.md) shows that the true positive untruncated Poisson pressure at \(\theta_0\) is \(\max(2,\Lambda_K(\theta_0))\). Both alternatives occur: the cube is on the ideal side, whereas the regular hexagonal bipyramid with unit rim radius and height 6 to each apex is strictly on the \(2\) side. In fact for the regular \(N\)-gonal bipyramid \(K_N\) with unit rim radius and height \(N\) to each apex,
\[
 \Lambda_{K_N}(2/A_N)=\frac{4+8\pi^2}{9N}+O(N^{-3}).
 \tag{1}
\]
Thus the gap between the ideal pressure and the actual critical pressure can approach 2. The limit in the hull sample size is taken separately for each fixed polytope, before taking \(N\to\infty\).

## 1. Scalar bound from the quadrant sweep

For unit planar quadrant intensity, let \(h(x)\) be the lower hull and \(A_T^{\rm sc}=\int_1^{e^T}h(x)\,dx\). Then for every \(0<t<1\),
\[
 \frac23t\le
 \liminf_{T\to\infty}\frac1T\log\mathbb E e^{tA_T^{\rm sc}}
 \le
 \limsup_{T\to\infty}\frac1T\log\mathbb E e^{tA_T^{\rm sc}}
 \le q(t),\qquad q(t)=\frac{\sqrt{1+8/(1-t)}-3}{2}.
 \tag{2}
\]
The lower bound is Jensen using \(\mathbb E A_T^{\rm sc}=2T/3\), as in the [cube note](random-polytope-wall-surface-cube-cutoff.md). For completeness the matching first derivative at zero has a short independent upper argument. Swap axes and apply reciprocal dilations, so the scalar area has the law of the integral of the horizontal width between heights \(e^{-T}\) and 1. Use the same lower hull sweep and facet-crossing initialization as in that cube note, with iid pivot marks \(E_i\sim\operatorname{Exp}(1)\) independent of ratios \(R_i\) of density \(2(1-r)\) on \(0<r<1\). These marks are the classical [Groeneboom kernel](https://arxiv.org/abs/1109.3118), Theorem 2.1, Corollary 1, equation (2.2); the proof here uses the exact area accounting rather than an angle-independence assertion.

The empty starting facet triangle has area \(D_0\). Its starting partial area plus telescoping initial term is at most \(D_0\): if its line is \(x+a_0 y=X_0+a_0Y_0\), the quantity \(C_0=X_0Y_0+a_0Y_0^2/2\) is the triangle area below \(Y_0\), and the starting partial area from \(Y_0\) to 1 is the area below the same line in that band. The two-point Palm formula at the unique facet crossing height 1 gives \(\mathbb E e^{tD_0}=(1-t)^{-2}\): the crossing-facet density is \(e^{-D_0}\) times the two endpoint Lebesgue measure on the admissible geometric pairs, and under intensity \(1-t\) its integral with density \((1-t)^2e^{-(1-t)D_0}\) is one.

Put \(L_i=-\log R_i\), \(\ell=T+\log Y_0\), and \(N=\min\{k\ge1:\sum_{i<k}L_i>\ell\}\) when \(\ell>0\). Include the last crossing segment in full. Telescoping the nonnegative area gives \(A_T^{\rm sc}\le D_0+\sum_{i<N}E_i\) in the swapped/dilated representation. If \(\ell\le0\), the starting triangle alone suffices. Under the tilted iid mark law of density \(e^{tE}R^{q(t)}\) relative to the original law, normalization follows from \((q+1)(q+2)=2/(1-t)\). Change measure termwise at \(N=k\): the weight \(e^{t\sum_{i<N}E_i}\) becomes \(e^{q\sum_{i<N}L_i}\). The tilted \(L\) density is proportional to \(e^{-(q+1)L}(1-e^{-L})\); its tail is between positive constant multiples of \(e^{-(q+1)L}\) for all thresholds \(L\ge0\). Thus the conditional residual over each threshold has tail \(\le C_t e^{-(q+1)u}\), uniformly. Conditioning on the pre-crossing increments and summing the mutually exclusive crossing steps yields a uniformly bounded \(q\)-moment of the exponentiated overshoot. Since \(\ell\le T\), the conditional moment is at most \(C_t e^{qT+tD_0}\). Averaging the initial triangle proves (2). In particular \(q(t)=\frac23t+O(t^2)\), and \(q(t)\le 2t/[3(1-t)]\) by \(q(q+3)=2t/(1-t)\).

## 2. One geometric angle controls each marginal, not its joint law

Let \(\beta_E\in(0,\pi)\) be the exterior dihedral angle of an edge \(E\), that is, the opening of its polar normal arc. Parameterize it by \(0<\phi<\beta\). The transverse support weights of the two incident unit rays are \(\sin\phi,\sin(\beta-\phi)\). Define
\[
  w_\beta(\phi)=\frac{\sin\phi\sin(\beta-\phi)}
                     {\sin\phi+\sin(\beta-\phi)},\qquad
  W(\beta)=\int_0^\beta w_\beta(\phi)d\phi.
\]
At the uniform critical parameter \(\theta_0=2/A\), one half's contribution to the exponent of the ideal block has the form \(\int_0^\beta w_\beta(\phi) B_T(\phi)d\phi\), where each \(B_T(\phi)\) has distribution \(A_T^{\rm sc}\). Indeed the established angular measure for a single half is \(d\phi/2\); pooling the two rescaled heights at a fixed angle gives scalar intensity \(A^{-1}(\csc\phi+\csc(\beta-\phi))\). Under normalization to unit intensity the multiplier \(\theta_0/2=1/A\) gives precisely \(w_\beta\). Neither the pooling nor this notation makes the \(B_T(\phi)\)'s independent.

Jensen with probability weights \(w_\beta(\phi)d\phi/W(\beta)\) gives an exponential upper bound by the common scalar moment at \(t=W(\beta)\); Jensen in probability gives the lower bound \(2W(\beta)T/3\) for the logarithmic moment. The upper bound is applicable since \(W(\beta)\le(1-\cos\beta)/2<1\) by the arithmetic-geometric mean inequality. The two ideal halves of each geometric edge are independent and identical under uniform boundary sampling, and the normalization is \(2T\). Summing (2) therefore gives
\[
 \frac23\sum_E W(\beta_E)
     \le \Lambda_K(2/A)
     \le \sum_E q(W(\beta_E)).                              \tag{3}
\]
For \(0\le \phi\le\beta\), the harmonic product \(uv/(u+v)\) is coordinatewise increasing, so replacing the sines by their arguments gives \(W(\beta)\le\beta^2/6\). This substitution is multiplicatively \(1+O(\beta^2)\) for small \(\beta\), uniformly throughout the interval, hence \(W(\beta)=\beta^2/6+O(\beta^4)\). In any family with maximal angle tending to zero, (2)–(3) give \(\Lambda_K(2/A)=\frac19\sum_E\beta_E^2+O(\sum_E\beta_E^4)\).

## 3. Tall bipyramids

Take rim sites \((\cos(2\pi i/N),\sin(2\pi i/N),0)\) and apices \((0,0,\pm N)\). Put \(r=\cos(\pi/N)\) and \(\gamma=\arctan(r/N)\). The outward normals of the triangular upper and lower facets on each rim side have the same midpoint longitude and latitudes respectively \(+\gamma,-\gamma\): the supporting planes are \(e_{\rm mid}\cdot(x,y)\pm rz/N=r\). There are \(N\) rim edges with angle \(2\gamma\le 2/N\) and \(2N\) side edges between same-latitude normals separated by longitude \(2\pi/N\). Their angles are \(2\arcsin(\cos\gamma\sin(\pi/N))\le2\pi/N\). Hence
\[
 \sum_E\beta_E^2\le(4+8\pi^2)/N,\qquad
 \sum_E\beta_E^2=(4+8\pi^2)/N+O(N^{-3}),
\]
the latter by the displayed angle formulas, and \(\sum_E\beta_E^4=O(N^{-3})\). This and (3) prove (1).

For the specific hexagonal example \(N=6\), all \(W\le\pi^2/54<5/27\) and \(\sum_E\beta_E^2<(4+80)/6=14\). Thus \(\Lambda_{K_6}(2/A_6)\le(9/11)\sum_E W<21/11<2\), using \(q(t)\le2t/[3(1-t)]\). The true critical pressure is exactly 2. The \(n^2\) mechanism is genuinely dominant here, whereas in the cube \(\Lambda(1/3)>2\). No fixed-size endpoint is inferred. \(\square\)

**Literature scope.** The scalar tilt is only a comparison for an established Poisson quadrant process; its pivot law is not a priority claim. Targeted searches returned the classical scalar hull papers and modern estimates for other random-polytope models, not the Poisson wall-sampling critical endpoint or its two alternative mechanisms.
