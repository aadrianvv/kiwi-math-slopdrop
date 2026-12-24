# Ordinary bounded primitives are preserved by every disk subordination

**Theorem.** For every holomorphic self-map \(\omega\) of \(\mathbb D\), the linear operator
\[
 (\mathcal V_\omega F)(z)=\int_0^z F'(\omega(\zeta))\,d\zeta
\]
maps \(H^\infty(\mathbb D)\) into itself, and
\[
 \|\mathcal V_\omega\|_{H^\infty\to H^\infty}
 \ \le C\exp d_{\mathbb D}(0,\omega(0)).
 \tag{1}
\]
Distances here have curvature \(-1\). In particular there is an absolute bound when \(\omega(0)=0\). The order in the initial value is sharp as \(|\omega(0)|\to1\): use the constant map \(\omega=b\) and a unit disk automorphism \(F\) sending \(b\) to zero, so \(\|\mathcal V_\omega F\|_\infty=(1-|b|^2)^{-1}\).

**Geometric consequence.** For any hyperbolic plane domain \(\Omega\), take a universal cover \(p:\mathbb D\to\Omega\) with \(p(0)=a\). The property that every \(f\) with \(f'(\mathbb D)\subset\Omega,\ f'(0)=a\) is bounded is equivalent to boundedness of the single primitive of \(p\), or geometrically to
\[
 \sup_{\gamma,T}\left|\int_0^T \gamma(t)\,\tfrac12\operatorname{sech}^2(t/2)\,dt\right|<\infty,
 \tag{2}
\]
where \(\gamma\) ranges over projections of unit-speed hyperbolic rays in the universal covering plane based over \(a\). This gives boundedness at every other starting derivative value as well, with uniform norms after fixing that value and subtracting \(f(0)\).

This is a same-package strengthening of the ordinary-primitive part of [Kim–Sugawa's problem, printed p. 278](https://ftp5.gwdg.de/pub/EMIS/journals/AASF/Vol33/vol33pp273-279.pdf#page=6), which asks only for \(\Omega\) in the right half-plane. The half-plane proof separately gives a positive-measure potential criterion, also at fractional orders; neither the positivity assumption nor any radial variation bound for \(F\) is used here. [MacGregor–Sterner (1998), §§1–2](https://dlibra.umcs.lublin.pl/Content/30432/PDF/czas4050_52_1_1998_13.pdf#page=2) use sufficient geometric growth estimates for derivative-range problems; no such growth assumption is needed in (2). The operator itself is the \(g\equiv1\) case of the generalized composition operator introduced by [Li–Stević (2008)](https://www.sciencedirect.com/science/article/pii/S0022247X07008098), who studied Zygmund and Bloch-type spaces rather than this \(H^\infty\) endpoint. The Volterra operator treated by [Smith–Stolyarov–Volberg](https://arxiv.org/abs/1604.05433) is \(\int F(\zeta)g'(\zeta)d\zeta\) with fixed \(g\), not \(\mathcal V_\omega\). Targeted searches for subordination of bounded primitives and integration–composition–differentiation operators did not locate (1). We claim no result here for fractional differentiation of arbitrary complex-range functions.

## 1. A variation bound for self-maps of a half-plane

Let \(W\) be analytic in the right half-plane with positive real part. For \(t\ge0\) put \(v(t)=e^{-t}W(e^t)\). For every \(t_0\ge0\),
\[
 \int_{t_0}^{\infty}(|v'(t)|+|v''(t)|)\,dt
 \ \le C |v(t_0)|.
 \tag{3}
\]
Use the Herglotz formula on the half-plane, with \(x=e^t\):
\[
 W(x)=a x+i b+\int_{\mathbb R}
 \left(\frac{1+y^2}{x-iy}-iy\right)d\nu(y),
 \quad a\ge0,\quad b\in\mathbb R,\quad \nu\ge0,\quad \nu(\mathbb R)<\infty .
\]
This is the disk formula after Cayley conjugation, with \(a\) the mass at infinity. The real and imaginary kernels for \(v\) are respectively
\[
 R_y(t)=\frac{1+y^2}{x^2+y^2},\qquad
 I_y(t)=-\frac{y}{x}+\frac{y}{x}R_y(t)
       =-\frac{xy}{x^2+y^2}+\frac{y}{x(x^2+y^2)}.
\]
Each \(R_y\) decreases; if \(\theta=x^2/(x^2+y^2)\), then \(R'_y=-2\theta R_y\), with \(0\le\theta\le1\) increasing. Thus the first and second derivatives have total \(L^1([t_0,\infty))\) bounded by \(C R_y(t_0)\) (differentiate once again and use the total variation of \(\theta\) and \(R_y\)).

Split the imaginary integral at \(|y|=x_0=e^{t_0}\). For \(|y|\le x_0\), keep the first expression for \(I_y\) and combine \(-y/x\) with \(b/x\) into one term \(\beta/x\). The residue \((y/x)R_y(t)\) has size at \(t_0\) and first two derivative \(L^1\)-norms at most \(C R_y(t_0)\), using \(|y|/x\le1\) and the product rule. For \(|y|>x_0\), the second expression is a constant-sign translate of \(-1/(2\cosh t)\) times \(1-e^{-2t}\). Its value at \(t_0\) and first two derivative \(L^1\)-norms are uniformly bounded on \(t\ge t_0\ge0\). The mass of this part is at most \(2\int R_y(t_0)d\nu\), since \(R_y(t_0)\ge1/2\) there. In particular \(|\beta|/x_0\le|\operatorname{Im}v(t_0)|+C\operatorname{Re}v(t_0)\). Summing the bounds proves (3), including justification of differentiation by local domination of the kernels.

## 2. From lag blocks to integration by parts

Fix \(|\eta|=1\) and a finite integration endpoint. Write \(r(t)=\tanh(t/2)\), \(w(t)=\omega(r(t)\eta)\), \(s(t)=d_{\mathbb D}(0,w(t))\), \(\ell(t)=t-s(t)\). Schwarz–Pick implies that \(w\) is hyperbolically \(1\)-Lipschitz, so the lag is nondecreasing and bounded below by \(-s(0)\). On a block \(j\le\ell<j+1\), take the direction \(\zeta\) of \(w\) at its final time (any direction if that point is zero). Every \(w(t)\) in the block has hyperbolic distance \(O(1)\) from \(r(t-j)\zeta\), with an absolute constant. Indeed, if \(S\) is the final base distance, the distance to the final point is at most \(S-s+1\). For \(S,s\ge1\), the cosine law bounds the squared sine of half their angle by \(C e^{|S-s|-S-s}\le C e^{-2s}\), since \(S\ge s-1\). A second application of the cosine law gives the assertion because the reference radius has base distance \(t-j\in[s,s+1]\). If either base distance is less than one then \(s\le2\), and bounded base distances give the same conclusion. This includes possibly revisited radii.

On the block use the analytic half-plane map
\[
 W(x)=\frac{1+\overline\zeta\,\omega(\eta(x-1)/(x+1))}
             {1-\overline\zeta\,\omega(\eta(x-1)/(x+1))},\qquad x=e^t .
\]
It sends the reference point in the comparison to \(e^{t-j}\) by the target Cayley map. Dilation is a half-plane isometry, and a fixed-radius hyperbolic ball about \(1\) stays in a fixed compact subset of the half-plane. Thus, with \(\delta=e^{-j}\) and \(v=W(e^t)/e^t\), on the block
\[
 \operatorname{Re}v\ge c\delta,\qquad |v|\le C\delta,\qquad e^{-t}\le\delta .
 \tag{4}
\]
The constants are absolute. By (3) at the initial time of the block (use its closure by continuity), \(\int_{\rm block}(|v'|+|v''|)\le C\delta\).

Define \(\widetilde F(W)=F(\zeta(W-1)/(W+1))\), bounded by \(\|F\|_\infty\) on the half-plane, and \(K(t)=(v(t)+e^{-t})/(1+e^{-t})\). Up to the fixed unit factor \(\eta/\zeta\), the integrand of \((\mathcal V_\omega F)(r\eta)\) in the \(t\)-variable is
\[
 x K(t)^2\,\widetilde F'(W(x)).
 \tag{5}
\]
This follows by differentiating the two Cayley maps. Equations (3)–(4) give \(\sup |K|\le C\delta\) and \(\int |K'|\le C\delta\): the additional term is bounded by \(C(1+\delta)e^{-t_0}\le C'\delta\), since \(t_0\ge0\) and \(e^{-t_0}\le\delta\). Cauchy's estimate \(|\widetilde F'(W)|\le C\|F\|_\infty/\operatorname{Re}W\) makes (5) at most \(C\delta\|F\|_\infty\) pointwise.

Take a smooth cutoff \(\chi\) of the complex variable \(v'/\delta\), equal to one on \(|v'|\le c\delta/4\) and vanishing for \(|v'|\ge c\delta/2\). The part with \(1-\chi\) has time length \(O(1)\) by the \(L^1\) bound on \(v'\), so its integral is \(O(\delta\|F\|_\infty)\). For the other part, \(dW(e^t)/dt=x(v+v')\), and (5) times \(\chi\) is
\[
 B(t)\frac{d}{dt}\widetilde F(W(e^t)),\qquad
 B(t)=\frac{\chi K(t)^2}{v(t)+v'(t)}
\]
with \(B=0\) off the cutoff. On its support the denominator has modulus at least \(c\delta/2\). Consequently \(\sup |B|\le C\delta\), and differentiation bounds its total variation by
\(C\int (\delta|\chi'|+|K'|+|v'|+|v''|)\le C'\delta\).
Integration by parts gives another \(O(\delta\|F\|_\infty)\), independent of the block duration. Finally sum \(\delta=e^{-j}\) over \(j\ge-\lceil s(0)\rceil\), uniformly in the radial endpoint and direction. This proves (1).

For (2), if the cover primitive \(F\) is bounded, every analytic derivative with image in \(\Omega\) lifts as \(p\circ\omega=F'\circ\omega\), so (1) applies (with any fixed lift of the initial value). Necessity follows by choosing the derivative \(p\) itself. The formula for \(r'(t)\) makes (2) exactly the boundedness condition for this primitive in the covering disk. No regularity of \(\partial\Omega\) or assumption of simple connectivity is needed.