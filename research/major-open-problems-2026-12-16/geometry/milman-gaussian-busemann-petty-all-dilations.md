# Milman's Gaussian Busemann–Petty dilation question is negative in dimensions five and six

**Original question and prior.** V. Milman's question, printed as [Zvavitch, *Gaussian measure of sections of dilates and translations*, Question 1, p. 2 (2006)](https://www.math.kent.edu/~zvavitch/zvavitch_sections_shifts_dilates.pdf#page=2), asks whether for convex origin-symmetric bodies \(K,L\subset\mathbb R^n\),
\[
 \gamma_{n-1}(tK\cap H)\le \gamma_{n-1}(tL\cap H)
 \quad\text{for every central hyperplane }H\text{ and every }t>0
\]
implies \(\gamma_n(K)\le\gamma_n(L)\). Zvavitch's Theorem 1 gives a negative answer for \(n\ge7\) and explicitly leaves \(n=5,6\) open. [Lafi–Zvavitch, Question 3 and Theorems 3–4 (arXiv:2403.15682v2; CMB 2025)](https://arxiv.org/html/2403.15682v2#S4), likewise [Oberwolfach Report 58/2024, printed p. 3335](https://publications.mfo.de/bitstream/handle/mfo/4274/OWR_2024_58.pdf?sequence=1#page=35), extend the question to log-concave densities. They prove a radial counterexample for \(n\ge7\), and a different, possibly nonradial, example for \(n\ge5\); they expressly retain the rotationally invariant \(n=5,6\) problem. The theorem below gives both missing dimensions, and in fact a single mechanism for all \(n\ge5\) and every decreasing radial density. Positive results for \(n\le4\) already follow from the ordinary, \(t=1\) weighted comparison theorem of [Zvavitch 2005](https://www.math.kent.edu/~zvavitch/GBP_Zvavitch.pdf) for positive continuous even densities. This completes Milman's Gaussian dimension cutoff; it is not a counterexample with either body required to be a ball.

**Theorem.** For every \(n\ge5\) there exist convex origin-symmetric \(C^\infty_+\) bodies \(K_0,L_0\subset\mathbb R^n\) of revolution about the same axis, with \(|K_0|>|L_0|\), such that for **every** bounded nonnegative nonincreasing function \(p:[0,\infty)\to\mathbb R\), every \(t>0\), and every central hyperplane \(H\),
\[
 \int_{t K_0\cap H}p(|x|)\,d\lambda_H(x)
 \le \int_{t L_0\cap H}p(|x|)\,d\lambda_H(x). \tag{1}
\]
In particular (1) holds for every radial ball cutoff. For each such \(p\) with positive finite right limit at zero, sufficiently small common dilates \(K=\lambda K_0,L=\lambda L_0\) give \(\mu_p(K)>\mu_p(L)\) for the full measure \(d\mu_p(x)=p(|x|)\,dx\), while retaining (1). The same holds for a locally bounded radial profile on every bounded scale; log-concavity is not needed. The use of \(\gamma_{n-1}\) versus the restriction of the \(n\)-dimensional Gaussian density to \(H\) changes both sectional integrals by the same constant.

## 1. A sign-separated Funk transform construction

Write \(m=n-1\) and \(\nu=(n-4)/2\). Let \(e=e_n\) be the axis, \(x=(v\cdot e)^2\) for \(v\) on the sphere, and \(y=|\operatorname{proj}_{H}e|^2\) for a central hyperplane. On the equator \(H\cap S^{n-1}\) with probability area measure, if \(y>0\), \(x\) has density proportional to
\[
 y^{-\nu-1/2} x^{-1/2}(y-x)_+^\nu\,\mathbf1_{\{x>0\}}.
\]
In fact \(x/y\) is the square of one coordinate of a uniform point on \(S^{n-2}\), of law \(\mathrm{Beta}(1/2,(n-2)/2)\). On the whole sphere the density of \(x\) is proportional to \(x^{-1/2}(1-x)^{(n-3)/2}\).

Choose \(x_0=1/2\). For a small \(b>0\) use the three points \(x_1=x_0-b,x_2=x_0,x_3=x_0+b\). For \(n\ge6\) take \(\alpha=1/2\); for \(n=5\) take \(\alpha=1/\sqrt2\). In either case the signed configuration \(+\delta_{x_2}-\alpha\delta_{x_1}-(1-\alpha)\delta_{x_3}\) has nonpositive integral against \(x\mapsto(y-x)_+^\nu\) for every real \(y\). For \(n\ge6\) this is just convexity of that kernel. For \(n=5\) and \(y\le x_2\) the assertion is automatic. If \(x_2<y\le x_3\), divide by \(\sqrt{y-x_1}\): the ratio \(\sqrt{(y-x_2)/(y-x_1)}\) is increasing up to \(1/\sqrt2\). If \(y\ge x_3\), the exact ratio
\[
 \frac{\sqrt{y-x_2}-\sqrt{y-x_3}}{\sqrt{y-x_1}-\sqrt{y-x_3}}
 =\frac12\,\frac{\sqrt{y-x_1}+\sqrt{y-x_3}}
                   {\sqrt{y-x_2}+\sqrt{y-x_3}}
 \le\frac1{\sqrt2}
\]
uses \(\sqrt{y-x_1}\le\sqrt2\,\sqrt{y-x_2}\). This proves the assertion also at all horizons. The same inequalities hold after a common translation of the three points.

Let \(\chi\) be a nonnegative smooth bump of integral one supported in a sufficiently small interval \((-\eta,\eta)\), \(\eta<b/4\). Define
\[
 G(x)=\chi(x-x_2)-\alpha\chi(x-x_1)-(1-\alpha)\chi(x-x_3),
 \qquad g(v)=\sqrt{x}\,G(x),\quad x=(v\cdot e)^2 .
\]
The supports lie in \((0,1)\), so \(g\) is even and smooth on the sphere, including at its equator and poles. The last kernel inequality can be integrated against the common shift distributed with density \(\chi\); hence
\[
 R g(H)\le 0\qquad\text{for every central }H, \tag{2}
\]
where \(R\) is the equatorial probability average. The factor \(\sqrt{x}\) cancels the density factor \(x^{-1/2}\). When \(y=0\) the left side is zero since \(g\) vanishes near \(x=0\). In particular, smoothing the packets has preserved the inequalities **exactly**, even in directions where the original triple had zero transform.

## 2. First-order gain and strict radial separation

Consider the round cylinder \(C=B_2^{n-1}\times[-1,1]\), with radial function in the \(x\)-coordinate
\[
 \rho_C(x)=\min\{(1-x)^{-1/2},x^{-1/2}\}.
\]
It has a strict peak at \(x_0=1/2\). Define the whole-sphere weight \(F_C(x)=\rho_C(x)(1-x)^{(n-3)/2}\). On the left and right of \(x_0\), respectively, it is \((1-x)^\nu\) and \(x^{-1/2}(1-x)^{\nu+1/2}\). The positive magnitudes of the left and right derivatives at \(x_0\) are \(2^{1-\nu}\nu\) and \(2^{1-\nu}(\nu+1)\). Hence
\[
 F_C(x_2)-\alpha F_C(x_1)-(1-\alpha)F_C(x_3)
 =2^{1-\nu}\big((1-\alpha)(\nu+1)-\alpha\nu\big)b+o(b)>0. \tag{3}
\]
For \(\nu\ge1\) the parenthesis is \(1/2\). For \(\nu=1/2\) it is \(3/2-\sqrt2>0\). Fix \(b\) sufficiently small so (3) is strict. Shrink the packet width \(\eta\) so its integrated version against \(\chi\) stays strict, and so the minimum cylinder radius on the **whole** positive packet strictly exceeds the maximum radius on the **whole** union of the two negative packets. This is possible by the strict peak and disjoint fixed centers. These are two independent open inequalities in the uniform topology of the base radial function.

Now approximate the cylinder by an explicitly smooth strictly curved convex body of revolution \(L_0\). For an even integer \(q\) sufficiently large, use
\[
 L_0=\{(z,w): |z|_2^q+|w|^q+2^{-q}(|z|_2^2+w^2)^{q/2}\le1\},
 \quad z\in\mathbb R^{n-1},\quad w\in\mathbb R .
\]
The defining function is a smooth convex polynomial, whose Hessian is positive definite away from the origin from the last term; the regular unit level has everywhere positive curvature. Its defining gauge lies between \(\max(|z|_2,|w|)\) and \(3^{1/q}\max(|z|_2,|w|)\), so the radial functions converge uniformly to the cylinder's. Its radial function \(\rho\) therefore retains the strict separation of the packet radii and, by the positive integrated version of (3) and the whole-sphere density in §1, satisfies
\[
 \int_{S^{n-1}}\rho(v)\, g(v)\,d\sigma(v)>0. \tag{4}
\]
The normalization of the surface measure is immaterial here.

For a fixed sufficiently small \(a>0\), define
\[
             \rho_{K_0}(v)^m=\rho(v)^m+a\,g(v).
\]
This is positive and \(C^\infty\), and \(K_0\) stays strictly convex with everywhere positive curvature: its homogeneous gauge is \(C^2\)-close on the sphere to the gauge of \(L_0\), whose Hessian is positive on the nonradial tangent space. All symmetries needed are preserved. By differentiating the polar volume formula at \(a=0\), the derivative of \(|K_0|\) is \((1/m)\int_{S^{n-1}}\rho\,g\,dS\), strictly positive by (4), so fix \(a\) small with \(|K_0|>|L_0|\).

## 3. Exact comparison at every dilation and every radial cutoff

Choose a pivot radius \(r_*\) strictly between the maximum base radius of the negative packets and the minimum base radius of the positive packet. For \(g(v)>0\), every radius between \(\rho(v)\) and \(\rho_{K_0}(v)\) is \(>r_*\), because the perturbation increases the radius there. For \(g(v)<0\), every intermediate radius is \(<r_*\), because the perturbation decreases the radius there. In particular this is a uniform one-sided interval comparison, not merely a first-order statement at the base radii.

On any ray of \(H\), substituting \(u=r^m\) in the sectional radial integral gives
\[
 \int_{t\rho(v)}^{t\rho_{K_0}(v)}p(r)\,r^{m-1}dr
 =\frac{t^m}{m}\int_{\rho(v)^m}^{\rho(v)^m+a g(v)} p(t u^{1/m})\,du
 \ \le\ \frac{a t^m}{m}\,p(t r_*)\, g(v).
\]
For a positive-length interval the integrand is at most the pivot value. For the reversed interval it is at least the pivot value, and reversing the sign gives the same upper bound. This uses only monotonicity and stays true for step functions. Integrate over \(H\cap S^{n-1}\) and use (2). This proves (1) for all \(t>0\) without any scale-dependent amplitude or continuity of the radial profile away from zero.

If \(p\) has positive finite right limit \(p(0+)\), then \(\lambda^{-n}\mu_p(\lambda A)\to p(0+)|A|\) for each of these compact bodies, by the change of variables and bounded convergence. Thus for all sufficiently small \(\lambda>0\) full mass is strictly larger on \(\lambda K_0\) than on \(\lambda L_0\); (1) stays valid by absorbing \(\lambda\) into \(t\). If a strictly positive density is used, one may further shrink \(K\) a tiny amount to make the sectional inequalities strict for *every* \(t,H\), by set inclusion and positivity on the removed open shell in each section; the full-mass gap persists by continuity.

**Distinct prior approaches.** The classical theorem about standard sections alone (positive up to dimension four, negative above) does not automatically order every dilation. The \(n\ge7\) constructions of Zvavitch and Lafi–Zvavitch use bodies compared with a Euclidean ball and volume-section constructions of Giannopoulos and Bourgain. Here the nonround cylinder-based comparator provides a strict radial separation between the positive and negative perturbation sites, which is what turns a single exact Funk inequality into all the sectional inequalities for radial profiles. No statement is made about keeping the comparator a ball in dimensions five and six, or about an arbitrary prescribed *nonradial* log-concave density. A counterexample for an intersection-body level-set measure already follows by taking the Gaussian (whose level body is a Euclidean ball), if the question is posed universally over such measures. Targeted searches did not locate an exact prior solution for the missing rotationally invariant dimensions.
