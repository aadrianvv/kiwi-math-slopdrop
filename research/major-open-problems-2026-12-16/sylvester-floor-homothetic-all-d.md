# Flat-floor homothetic frusta: strict stochastic monotonicity in every dimension

Let \(d\ge2\) and let \(F\) be any full-dimensional compact convex set in \(\mathbb R^{d-1}\), used as the floor \(F\times\{0\}\). For \(H>0,\ b'\in\mathbb R^{d-1},\ \eta\ge0\), let
\[
 K_\eta=\{(yb'+(1-(1-\eta)y/H)u,y):0\le y\le H,\ u\in F\}.
\]
Equivalently this is the convex hull of the floor and its translate/homothetic copy of ratio \(\eta\) in the parallel plane \(y=H\). The value \(\eta=0\) means a mountain; \(\eta=1\) means a (possibly oblique) prism. Expanding frusta are included.

**Theorem.** For any \(0\le \eta_A<\eta_B<\infty\), there is a single measure-preserving map from uniform \(K_{\eta_A}\) to uniform \(K_{\eta_B}\) carrying each individual strict exposure relative to the floor and any finite selection of other sample points to strict exposure. In particular for iid uniform samples the entire subset-of-exposed-labels couples monotonically, and for every \(n\ge2\)
\[
                 Q_{K_{\eta_A}}^F(n)<Q_{K_{\eta_B}}^F(n),
\]
where \(Q_K^F(n)\) is the probability that all \(n\) samples lie on the boundary of the hull of the floor and the samples. This is a fixed-floor theorem, not the unanchored Sylvester–Blaschke conjecture; general nonhomothetic ceilings in \(d\ge3\) are not treated.

**Prior scope.** Marckert–Morin, [arXiv:2411.08456v2](https://arxiv.org/abs/2411.08456v2), [EJP 31 (2026), 114](https://doi.org/10.1214/26-EJP1563), prove the fixed-floor minimum for \(n=2\) over all containers and give three-dimensional mountain bounds. Their Remark 4.4 explicitly leaves the analogous prism lower bound unproved. The theorem below implies the mountain lower bound there for every prism, in particular \(Q_{\rm prism}^F(n) > (2^n/n!)\prod_{j=1}^n(3j-1)^{-1}\) for \(d=3,n\ge2\). The separate all-container planar lower bound is in the [companion flat-floor manuscript](sylvester-floor-all.md); here even the strict comparison between arbitrary two homothety ratios is proved in every dimension. Targeted primary searches did not locate this all-\(n\) comparison. No numerical evaluation of \(Q\) for a general floor or general \(n\) is claimed.

## 1. Homogeneous chart and the order on exposures

By a shear and height rescaling fixing the floor, take \(H=1,b'=0\) for both bodies. Set \(r_\eta=1-\eta\), \(h(z)=z_d\), \(C=\{s(u,1):s\ge0,u\in F\}\) and \(b_\eta=(0,\dots,0,r_\eta)\). The map \((x,y)\mapsto (x/y,1/y)=z\) for \(y>0\) maps the interior of \(K_\eta\) to the interior of the upward domain
\[
                z=b_\eta+sU,\quad U=(u,1),\ u\in F,\quad s\ge\eta.
\]
It has inverse volume density \(h(z)^{-d-1}\). In these radial coordinates the Jacobian is \(s^{d-1}\), so \(U\) is uniform on the base, independent of \(s\), and the radial probability density is proportional to
\[
                  f_\eta(s)=s^{d-1}(r_\eta+s)^{-d-1}\,,\qquad s>\eta.
\]
The transformation is valid even when \(r_\eta<0\), since \(r_\eta+s>1\) in the interior.

A sample is strictly exposed above the floor relative to a finite list precisely if its chart image uniquely minimizes \(\lambda\cdot z\) on the list for some \(\lambda\in\operatorname{int} C^*\). Indeed a strict supporting plane through the sample is \(\langle a,x\rangle+c y=b\) with \(b-\langle a,u\rangle>0\) for all \(u\in F\). Dividing its inequality by \(y\) gives the support \(\lambda\cdot z\ge c\) for \(\lambda=(-a,b)\); the converse is the same computation. A sample is almost surely either strictly separable from the convex hull of the floor and all the other samples, or inside its interior: condition on the other samples and use that the boundary of a compact convex set (including a lower-dimensional one) has ambient measure zero. Thus “lies on the boundary after adjoining this sample” is equivalent almost surely to the strict exposure notion. The argument works simultaneously for the finitely many subsets of a given iid sample.

## 2. A strict radial convexity lemma

Write \(P\) for the radial variable in \(K_{\eta_A}\) and \(s\) for the radial variable in \(K_{\eta_B}\). Couple the two by the common increasing CDF quantile \(q\in(0,1)\). For \(\eta\ne1\),
\[
 \tau_\eta(q)=\bigl[\eta^d+(1-\eta^d)q\bigr]^{1/d},\qquad
 s_\eta(q)=\frac{r_\eta\tau_\eta(q)}{1-\tau_\eta(q)};
 \qquad s_1(q)=\frac1{1-q}.
\]
In fact \(\tau=s/(r_\eta+s)\) satisfies \(d(\tau^d)/ds=d r_\eta f_\eta(s)\), so the formula is valid with either sign of \(r_\eta\). Set \(P=P(s)\) by this coupling and \(G(s)=s/P(s)\). We claim \(G\) is strictly convex and strictly decreasing on \(s>\eta_B\).

If neither ratio is one, put
\[
 \alpha=\frac{\eta_A^d-\eta_B^d}{1-\eta_B^d},\quad
 v(u)=u\,(\alpha u^d+1-\alpha)^{-1/d},\quad
 G(s)=s\,g(r_{\eta_B}/s),\quad g(z)=\frac{v(1+z)-1}{r_{\eta_A}} .
\]
This follows from \(\tau_A^d=\alpha+(1-\alpha)\tau_B^d\), hence \(v(1+r_{\eta_B}/s)=1/\tau_A\). On the relevant interval \(u>0,\ \alpha u^d+1-\alpha>0\), direct differentiation gives
\[
 v''(u)=-(d+1)\alpha(1-\alpha)\,u^{d-1}(\alpha u^d+1-\alpha)^{-2-1/d}.
\]
Now \(1-\alpha\) has sign \(r_{\eta_A}/r_{\eta_B}\), whereas \(\alpha/r_{\eta_B}<0\) by \(\eta_B>\eta_A\). Thus \(g''>0\), and its perspective has \(G''(s)=r_{\eta_B}^2 s^{-3}g''(r_{\eta_B}/s)>0\).

When \(\eta_A=1<\eta_B\), the formula is instead
\[
 G(s)=s\,\frac{(1+r_{\eta_B}/s)^{-d}-1}{\eta_B^d-1},
\]
again strictly convex as a perspective. When \(\eta_A<\eta_B=1\), it is
\[
 G(s)=\frac{s}{r_{\eta_A}}\left[\bigl(1-(1-\eta_A^d)/s\bigr)^{-1/d}-1\right],
\]
strictly convex by the same perspective differentiation with \(1/s\). Finally the normalized radial survival tail is asymptotic to \(c_\eta/s\) for a positive finite constant: \(f_\eta(s)\sim s^{-2}\). The common quantile therefore gives \(G(s)\) a finite positive limit at infinity. Strict convexity with a finite limit forces \(G'(s)<0\) everywhere in the open interval.

## 3. Transport of all strict support witnesses

Keep \(U\) unchanged and apply the radial quantile map just given. This is a measure-preserving bijection of the interiors up to null sets. Translation by \(b_{\eta_A}\) or \(b_{\eta_B}\) does not affect a unique minimizing index. Suppose \(P_i U_i\) uniquely minimizes \(\lambda\) on a given source list, with \(\lambda\in\operatorname{int} C^*\), and write \(k=\lambda\cdot(P_i U_i)>0\). On the image list, \(\lambda\cdot(s_j U_j)>kG(s_j)\) for \(j\ne i\), with equality for \(i\). By the tangent inequality for convex \(G\),
\[
 \lambda\cdot(s_j U_j)>k\{G(s_i)+G'(s_i)(s_j-s_i)\}\quad (j\ne i).
\]
Since \(h(s_j U_j)=s_j\), this says exactly that the image point \(i\) uniquely minimizes \(\lambda-kG'(s_i)h\). This is in \(\operatorname{int} C^*\) because \(h\) is strictly positive on \(C\setminus\{0\}\) and \(G'<0\). Add the harmless target translation to get the strict support witness in the original chart.

## 4. Positive-measure strict gain for all \(n\)

Choose any interior target radii \(s_2>s_1>\eta_B\). Strict decrease of \(G\) gives
\[
                     1<s_2/s_1<P(s_2)/P(s_1).
\]
Choose a line through the interior of \(F\), whose intersection with \(F\) has endpoints \(L,R\), and let \(U_i=(L+a_i(R-L),1)\) with \(0<a_2<a_1<1\). Choose \(a_1/a_2\) strictly between these two radial ratios. On this two-dimensional section of \(C\), for \(\gamma>1\) there is the exact criterion
\[
                       \gamma U_2-U_1\in C\quad\Longleftrightarrow\quad\gamma\ge a_1/a_2 .
\]
Indeed the normalized position on the line has parameter \((\gamma a_2-a_1)/(\gamma-1)\), which remains \(<1\) and is nonnegative precisely under that inequality. Strict membership above threshold is in \(\operatorname{int} C\), since the open line segment \((L,R)\) is in \(\operatorname{int}F\).

Thus the source second point is strictly dominated by the first in the cone order and cannot be exposed. The target pair is strictly incomparable, since its forward difference is outside \(C\) and its reverse difference has negative \(h\). To add any \(n-2\) target points, translate away \(b_{\eta_B}\) and write the target pair \(z_1,z_2\), \(\Delta=z_2-z_1\). There is \(\lambda\in\operatorname{int} C^*\) with \(\lambda\cdot\Delta=0\): take strict dual separators of \(\Delta\notin C\) and \(-\Delta\notin C\), perturb each slightly into the interior and combine with positive coefficients. Choose \(w\) with \(\lambda\cdot w=1\), and a linear form \(\xi\) with \(\xi(\Delta)=1,\xi(w)=0\). Use \(n\) distinct parameters \(t_i\in[0,1]\), including the two endpoints, on the arc
\[
                  z(t)=z_1+t\Delta+\epsilon(t^2-t)w .
\]
For small positive \(\epsilon\) the arc stays in the target interior, because the whole original chord is compact there. For each \(i\), \(\lambda-\epsilon(2t_i-1)\xi\) remains in \(\operatorname{int} C^*\) and uniquely minimizes along this arc at \(t_i\), by exact quadratic completion. Thus all target points are strictly exposed relative to the floor. Adding their inverse images cannot repair the strict cone domination of the source pair. The strict dual witnesses and strict source domination persist in an open neighborhood of this configuration; the continuous interior bijection and positive sampling density give it positive probability. This proves strictness.
