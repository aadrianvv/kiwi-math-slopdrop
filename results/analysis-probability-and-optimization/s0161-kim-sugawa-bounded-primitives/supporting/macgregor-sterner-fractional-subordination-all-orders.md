# All fractional derivative-range tests reduce to one universal cover

For \(\alpha>0\) define the inverse analytic coefficient multipliers
\[
 D_\alpha\!\left(\sum_{n\ge0}a_n z^n\right)
   =\sum_{n\ge0}\frac{\Gamma(n+\alpha+1)}{n!}a_nz^n,\qquad
 I_\alpha q(z)=\frac1{\Gamma(\alpha)}\int_0^1(1-r)^{\alpha-1}q(rz)\,dr .
\]
**Theorem.** For every analytic disk self-map \(\omega\) and \(F\in H^\infty(\mathbb D)\),
\[
 \bigl\|I_\alpha((D_\alpha F)\circ\omega)\bigr\|_\infty
   \le C_\alpha e^{\alpha d_{\mathbb D}(0,\omega(0))}\|F\|_\infty
 \tag{1}
\]
(curvature \(-1\)). The order in the initial value is sharp: for \(\omega=b\) constant use \(F(z)=(1-|b|^2)/(2(1-\overline b z))\), which has norm at most one and gives output \(1/[2(1-|b|^2)^\alpha]\).

In particular, for **any hyperbolic plane domain** \(\Omega\) and universal cover \(p:\mathbb D\to\Omega\) based at \(a\in\Omega\), the condition that every MacGregor–Sterner order-\(\alpha\) derivative with image in \(\Omega\) and initial value \(a\) has a bounded original function is equivalent to boundedness of the single function \(I_\alpha p\). The latter is also a geometric test by taking the supremum of absolute values over all finite radial truncations along projected hyperbolic rays, with the moving-endpoint weight in §2; the test is independent of the base value. Indeed, with \(k=\lfloor\alpha\rfloor\) their derivative is \(D_\alpha\) applied to \([f(z)-\sum_{j<k}a_jz^j]/z^k\), as seen in [MacGregor–Sterner (1998), eqs. (2)–(5)](https://dlibra.umcs.lublin.pl/Content/30432/PDF/czas4050_52_1_1998_13.pdf#page=2). Those formulas, their sufficient domain conditions, and their converse for a regular symmetric class are prior. For general ranges no regularity or simple-connectivity assumptions are used here. The proof extends the lag-block mechanism and ordinary-primitive result in the accompanying notes on [Kim–Sugawa, printed p. 278](https://ftp5.gwdg.de/pub/EMIS/journals/AASF/Vol33/vol33pp273-279.pdf#page=6); it is one package, not a second answer to their order-one problem.

## 1. Two estimates for analytic paths

Fix a positive integer \(N\). Say a smooth coefficient on a real interval has controlled derivatives through \(N\) if its supremum and the \(L^\infty\) and \(L^1\) norms of its derivatives of orders \(1,\ldots,N\) have fixed bounds. Products, and smooth functions with bounded derivatives on the ranges in question, preserve this property. A scaling of a coefficient means divide by the indicated scale before applying these tests.

For a holomorphic right-half-plane self-map \(P\), put \(v(t)=e^{-t}P(e^t)\), \(t\ge0\). The half-plane Herglotz estimate used in the ordinary-primitive companion gives, in all orders \(n\ge1\),
\[
 \int_{t_0}^{\infty} |v^{(n)}(t)|\,dt \le C_n |v(t_0)|,\qquad t_0\ge0. \tag{3}
\]
For clarity, in the Herglotz representation divided by \(x=e^t\) the real kernel is \(R_y=(1+y^2)/(x^2+y^2)\), and the imaginary one is \(I_y=-(y/x)+(y/x)R_y=-(xy)/(x^2+y^2)+(y/x)/(x^2+y^2)\), against a finite positive measure \(\nu(dy)\), in addition to \(a+ib/x\) with \(a\ge0\). Write \(\theta=x^2/(x^2+y^2)\). Every positive derivative of \(R_y\) is \(R_y\) times a polynomial in \(\theta\) vanishing at \(0\), by \(R_y'=-2\theta R_y,\ \theta'=2\theta(1-\theta)\); its \(L^1\) norm is therefore at most \(C_n R_y(t_0)\). For \(|y|\le x_0=e^{t_0}\) absorb \(-y/x\) into a single imaginary coefficient of \(1/x\), and the remaining \((y/x)R_y\) has value and derivative \(L^1\) bounds \(C_nR_y(t_0)\). For \(|y|>x_0\) use the second expression, a translate of a signed sech kernel times \(1-e^{-2t}\), whose value and derivative \(L^1\) bounds are uniform. This range has mass at most \(2\operatorname{Re}v(t_0)\). Evaluation at \(t_0\) bounds the absorbed coefficient divided by \(x_0\) by \(C|v(t_0)|\). These facts prove (3). The \(L^\infty\) derivative bounds on this tail follow by integrating the next derivative, since each positive derivative also belongs to \(L^1\) and tends to zero at infinity.

Now write \(r(t)=\tanh(t/2)\), \(w(t)=\omega(r(t)\eta)\) for \(|\eta|=1\), and \(s(t)=d_{\mathbb D}(0,w(t))\). The lag \(t-s(t)\) is nondecreasing by Schwarz–Pick and bounded below by \(-d_{\mathbb D}(0,\omega(0))\). In any truncated block \(j\le t-s(t)<j+1\), use the direction \(\zeta\) of its final point and set \(\delta=e^{-j}\). Then \(w(t)\) is at bounded hyperbolic distance from \(r(t-j)\zeta\). In fact, if \(S\) is its final base radius, the distance to that final point is at most \(S-s(t)+1\); the cosine law bounds the squared half-angle by \(C e^{-2s(t)}\) when both base radii exceed one, and the other case has bounded base radii. The same cosine law then compares to the spoke because its base radius differs from \(s(t)\) by at most one. Apply this to the half-plane self-map \(P(x)=(1+\bar\zeta\,\omega(\eta(x-1)/(x+1)))/(1-\bar\zeta\,\omega(\eta(x-1)/(x+1)))\). On the block \(P(e^t)=x\delta a(t)\), where \(\operatorname{Re}a\ge c>0,\ |a|\le C,\ x\delta\ge1\). By (3) at the initial time of the block, \(a\) has controlled derivatives in every fixed order.

## 2. Reduction of the fractional kernel, including the moving endpoint

Take \(m=\lfloor\alpha\rfloor+1,\ \beta=m-\alpha\in(0,1]\). The beta integral gives
\[
 D_\alpha F(w)=\Gamma(\beta)^{-1}\int_0^1
      \tau^\alpha(1-\tau)^{\beta-1}
      [(\xi^m F(\xi))^{(m)}]_{\xi=\tau w}\,d\tau .
 \tag{4}
\]
The bracket expands as a fixed combination of \((\tau w)^k F^{(k)}(\tau w)\), \(0\le k\le m\). In particular \(|D_\alpha F(w)|\le C_\alpha\|F\|_\infty(1-|w|)^{-\alpha}\): use Cauchy and integrate \((1-\tau)^{\beta-1}(1-|\tau w|)^{-m}\), splitting \(|w|\le1/2\) from the complementary case and scaling \(1-\tau\) by \(1-|w|\). This also directly proves (1) for output radii \(R\le1/2\) by Schwarz–Pick.

For \(R>1/2\) put \(T=\log((1+R)/(1-R))\). Evaluation of \(I_\alpha\) at \(R\eta\) has outer kernel \(R^{-\alpha}(R-r)^{\alpha-1}dr/\Gamma(\alpha)\), not \((1-r)^{\alpha-1}dr\). In hyperbolic time it is comparable to \(e^{-\alpha t}(1-e^{t-T})^{\alpha-1}dt\). The final layer \(T-1\le t\le T\) is bounded absolutely using (4), \(s(t)\le t+d_{\mathbb D}(0,\omega(0))\), and integrability of \((1-e^{t-T})^{\alpha-1}\) on this unit layer. On the rest set
\[
 \Lambda=(R-r(t))(x+1)=(1+R)-(1-R)x.
\]
It is bounded above and away from zero and has controlled derivatives in all fixed orders, since the positive-order derivatives are \(-(1-R)x\), with integral at most \(2\) up to the endpoint.

On one remaining lag block, change the inner variable at each fixed \(t\) by \(1-\tau=u/(x\delta)\). The two kernels of (4) and \(I_\alpha\) then contribute
\[
 x^{-m}\delta^{-\beta}u^{\beta-1}\,A_\alpha(t)\tau^\alpha\,du\,dt,\quad
 A_\alpha(t)=\frac{2 R^{-\alpha}\Lambda^{\alpha-1}(1+x^{-1})^{-\alpha-1}}
                    {\Gamma(\alpha)\Gamma(\beta)} .
 \tag{5}
\]
For each fixed \(u\) the time interval is the part of the block where \(x\delta\ge u\). Set \(q=1/(x\delta)\le1\), \(s_u=uq\le1\), \(\lambda=\delta/(1+u)\). The same Cayley transform of \(\tau w(t)\) is
\[
 Z_u=\frac{(2-s_u)P(x)+s_u}{s_u P(x)+2-s_u}=x\lambda b(t),\quad
 b=\frac{(2-s_u)a+s_u q}{(2-s_u)/(1+u)+(u/(1+u))a}.
 \tag{6}
\]
Both \(q\) and \(s_u\) are exponentials with controlled derivatives; the denominator in \(b\) has real part bounded away from zero. Thus \(b\) has controlled derivatives in every needed order. Also \(\operatorname{Re}b\ge c'>0\): the real part in the first quotient in (6) has numerator
\[
 ((2-s_u)^2+s_u^2)\operatorname{Re}P
   +s_u(2-s_u)(1+|P|^2)\ \gtrsim\ x\delta(1+u),
\]
and squared denominator \(O((1+u)^2)\). Finally \(x\lambda=x\delta/(1+u)\ge1/2\).

## 3. Integration by parts at fixed inner scale

For fixed \(u\) and term \(k\) of (4), we claim that after dropping the common factor \(\delta^{-\beta}u^{\beta-1}\) in (5), the integral over its time interval is at most \(C_\alpha\lambda^m\|F\|_\infty\). Terms with \(k=0\) are immediate from \(\int x^{-m}dt\le C_m\lambda^m\), because \(x\lambda\ge1/2\) at the interval start.

For \(k\ge1\) define \(\widetilde F(Z)=F(\zeta(Z-1)/(Z+1))\), bounded on the right half-plane. Repeated use of \(d/dw=(Z+1)^2(2\zeta)^{-1}d/dZ\) writes \(F^{(k)}(\tau w)\) as a fixed linear combination of \((Z_u+1)^{k+h}\widetilde F^{(h)}(Z_u)\), \(1\le h\le k\), with harmless unit factors. Thus the corresponding integrands have form
\[
 x^{k+h-m}\lambda^{k+h} A(t)\widetilde F^{(h)}(Z_u),
 \tag{7}
\]
where \(A\) has controlled derivatives through \(k\). Indeed its factors are \(A_\alpha(t),\tau^{\alpha+k},w(t)^k\), and powers of \(b+(x\lambda)^{-1}\); \((x\lambda)^{-1}=q+s_u\), and \(w=\zeta(1-2q/(a+q))\). The possible endpoint \(\tau=0\) causes no issue: the derivatives of \(\tau^{\alpha+k}\) through order \(k\) are bounded and their positive orders are \(L^1\), since the remaining power of \(\tau\) is always at least \(\alpha>0\) and each term has some positive derivative of \(\tau=1-s_u\).

Choose a smooth cutoff \(\chi(b')\) equal to one on \(|b'|\le c'/4\) and vanishing for \(|b'|\ge c'/2\). Its complement has time length \(O(1)\) by the \(L^1\)-bound on \(b'\). On it Cauchy's estimate gives \(|\widetilde F^{(h)}(Z_u)|\lesssim (x\lambda)^{-h}\|F\|_\infty\), so (7) is \(O(x^{k-m}\lambda^k\|F\|_\infty)\), at most \(C\lambda^m\|F\|_\infty\).

On the cutoff let \(Q=b+b'\), with \(|Q|\ge c'/2\); \(Z'_u=x\lambda Q\). Start \(A_0=\chi A\) and integrate by parts \(h\) times. After \(l\) integrations the coefficient of \(\widetilde F^{(h-l)}\) is \(x^{k+h-m-l}\lambda^{k+h-l}A_l\), with the recursion
\[
 A_{l+1}=-(A_l/Q)'-(k+h-m-l-1)A_l/Q.
\]
All these coefficients are supported in the cutoff, so the reciprocal is used only where bounded with controlled derivatives. Equivalently use a fixed smooth extension of reciprocal away from the forbidden disk in the \(Q\)-plane. The \(A_l\)'s have controlled derivatives through order \(h-l\), by this recursion. Each boundary term is bounded by \(C x^{k-m}\lambda^k\|F\|_\infty\le C\lambda^m\|F\|_\infty\). When \(k<m\), the integral remainder is bounded by \(\lambda^k\|F\|_\infty\int x^{k-m}dt\lesssim\lambda^m\|F\|_\infty\). When \(k=m\), the final recursion has zero multiplier on \(A_{h-1}/Q\), so \(A_h=-(A_{h-1}/Q)'\) is in \(L^1\) with uniform norm; this again gives the desired bound. This last derivative is essential: one must not pay the total duration of the lag block.

Returning the common factor from (5) gives the bound on the whole lag block
\[
 C_\alpha\|F\|_\infty\delta^{-\beta}\int_0^\infty
     u^{\beta-1}\left(\frac{\delta}{1+u}\right)^m\,du
   =C'_\alpha\|F\|_\infty\delta^\alpha .
\]
All integrations before this bound have finite radial endpoints, where the original functions are bounded and the beta integrals are absolutely integrable. The positive majorant in the displayed bound is integrable at both zero and infinity because \(\beta>0\) and \(m-\beta=\alpha>0\). Summing \(\delta^\alpha=e^{-\alpha j}\) from \(j\ge-\lceil d_{\mathbb D}(0,\omega(0))\rceil\), and adding the final layer, proves (1). Finally analytic covering lifts express every permitted fractional derivative as \(p\circ\omega\), and choose the fixed initial lift if the initial value is prescribed. Necessity is the derivative \(p\) itself. This proves the claimed exact one-cover criterion in the full MacGregor–Sterner coefficient convention.