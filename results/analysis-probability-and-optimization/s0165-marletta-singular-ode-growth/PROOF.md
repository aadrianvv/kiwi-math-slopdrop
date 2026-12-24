# Sharp growth in Marletta’s singular differential equation: the endpoint need not have order one half

Marletta’s [2010 ESF problem sheet, p. 1](https://nsa.fjfi.cvut.cz/problems/01_ESF_2010/2010-09/2010-09_ESF_Marletta.pdf#page=1) asks for the growth order in \(\lambda\) of the solution \(\psi(x,\lambda)\) normalized by \(\psi(0,\lambda)=1\) for
\[
i\varepsilon(f\psi')'+i\psi'=\lambda\psi.
\]
The displayed range in the original PDF is \(x\in(0,\pi]\), including the right endpoint. The given restrictions are \(0<\varepsilon<2\), \(f'(0)=1\), \(f>0\) on \((0,\pi)\), and an odd, \(2\pi\)-periodic \(C^2\) coefficient. The proposed order \(1/2\) is right at every interior point and at a simple final zero. It is false as a universal endpoint statement: the analytic choice \(f(x)=\sin x(1+\cos x)/2\) has endpoint order \(2/3\). There is a sharp general formula. The [2011/2012 IEOT publication](https://doi.org/10.1007/s00020-011-1929-5) is an “Open Problems” note by the same author; the exact inclusive-endpoint and coefficient claims here refer to the accessible ESF version, not to an unread journal full text.

## 1. General theorem and normalized solution

Let \(a\in C^1[0,L]\) satisfy \(a(0)=a(L)=0,\ a'(0)>0,\ a>0\) on \((0,L)\). Put \(E=-i\lambda\) and solve
\[
(a y'+y)'=E y,\qquad y(0,E)=1.
\]
For \(r>0\) write \(R_r(t)=2r/(1+\sqrt{1+4r a(t)})\), the positive solution of \(aR_r^2+R_r=r\), with \(R_r=r\) wherever \(a=0\). Then for every fixed \(0<x\le L\),
\[
\boxed{\displaystyle\quad
\log\max_{|E|=r}|y(x,E)|\ \sim\ \int_0^x R_r(t)\,dt
\qquad (r\to\infty).\quad} \tag{1}
\]
In particular, when \(\ell_x=\int_0^x a^{-1/2}<\infty\), this is \(\log \max |y(x,E)|\sim \ell_x\sqrt r\), so the entire order is \(1/2\) and its type at that order is \(\ell_x\). For the original problem \(a=\varepsilon f,\ L=\pi\); rotating the spectral parameter preserves the maximum. No assumptions on monotonicity of \(a\) away from the endpoints are required.

Indeed, let \(K_a(x,t)=1-\exp(-\int_t^x a(u)^{-1}\,du)\) for \(0<t<x<L\). Put \(K_a(L,t)=1\) for \(t<L\), because \(a(L)=0\) and \(a\in C^1\) imply divergence of the integral at \(L\). The formula
\[
y(x,E)=1+E\int_0^x K_a(x,t)y(t,E)\,dt \tag{2}
\]
has its unique continuous solution on \([0,L]\) by iteration, since \(0\le K_a\le1\) bounds the \(k\)-th coefficient by \(x^k/k!\). Continuity at singular endpoints follows by dominated convergence in the integrals. Differentiation for interior \(x\) gives
\[
a(x)y'(x,E)=E\int_0^x(1-K_a(x,t))y(t,E)\,dt,\qquad
S(x,E):=a y'+y=1+E\int_0^x y(t,E)\,dt .
\tag{3}
\]
Conversely, any regular solution with limit 1 at \(0\) has \(S(0)=1\): otherwise \(a y'\) would approach a nonzero constant, contradicting boundedness since \(a(x)\sim a'(0)x\). Solving the first-order equation \(a y'+y=S\) by an integrating factor then gives (2); the homogeneous term is removed by boundedness at the origin. Thus the entire function (2) agrees with the normalization in the question, including its continuous value at \(L\). Its Taylor coefficients in \(E\) are nonnegative; therefore \(\max_{|E|=r}|y(x,E)|=y(x,r)\), and (3) shows that \(1\le y(x,r)\le S(x,r)\) and \(y(\cdot,r)\) is increasing. We also have \(S(x,r)\le(1+r x)y(x,r)\).

## 2. Growth on regular subintervals and through the entrance

Fix a real \(r>0\). The system \(y'=(S-y)/a,\ S'=r y\) on any regular compact interval has nonnegative off-diagonal coefficients, so componentwise subsolutions and supersolutions compare from ordered initial data. For a test \(Y>0\) with logarithmic derivative \(Y'/Y=q R_r\) and test flux \(P=(1+a qR_r)Y\), the first equation is exact. Dividing the residual \(P'-rY\) by \(Y\) gives
\[
(q^2-1)aR_r^2+(q-1)R_r+q a'R_r\frac{1+aR_r}{1+2aR_r}. \tag{4}
\]
Here \(R_r'=-a' R_r^2/(1+2aR_r)\). For fixed \(q_+>1,\ 0<q_-<1\) and a compact regular interval \([s,x]\subset(0,L)\), the first term dominates uniformly at large \(r\). Thus \(q_+\) gives an upper comparison, and \(q_-\) a lower one. At \(s\) take the respective initial values \(Y_+(s)=S(s,r)\) and \(Y_-(s)=(1+a(s)q_-R_r(s))^{-1}\); both components are then ordered using \(S\ge y\ge1\). In particular,
\[
q_-\int_s^x R_r-O_s(\log(2+r))\ \le\ \log y(x,r)\
\le\ q_+\int_s^x R_r+\log S(s,r). \tag{5}
\]

For small \(s>0\), take a fixed \(c>0\) with \(a(t)\ge ct\) on \([0,s]\) and put \(\nu=1/c\). Then \(K_a(x,t)\le1-(t/x)^\nu\) there. For this upper kernel its application to \(t^{k-1}\) is \(x^k\nu/[k(k+\nu)]\), so (2) bounds \(y(s,r)\) by \(\sum_{k\ge0}(\nu s r)^k/(k!)^2\le e^{2\sqrt{\nu s r}}\). Using (3), \(\log S(s,r)\le2\sqrt{\nu sr}+O_s(\log(2+r))\). Divide (5) by \(\sqrt r\); on each regular interval \(R_r/\sqrt r\to a^{-1/2}\). Then take \(q_\pm\to1\) and \(s\downarrow0\). This proves (1) at each interior point because the same limiting integral is obtained by dominated convergence for \(\int_0^x R_r/\sqrt r\).

## 3. Simple and flat exit zeros

First suppose \(a'(L)<0\). For all sufficiently small \(\delta>0\), let \(s=L-\delta\); a fixed \(c>0\) now gives \(a(t)\ge c(L-t)\) on this last interval. Restarting the integrating-factor derivation of (2) at \(s\), the inhomogeneous initial term is a convex combination of \(y(s,r)\) and \(S(s,r)\), so is bounded by \(S(s,r)\). Consequently \(y(L,r)/S(s,r)\) is at most the terminal Volterra series for the linear exit \(a(t)=c(L-t)\) with constant seed \(1\) at \(s\). Set \(\nu=1/c\). In reverse distances \(0<t_1<\cdots<t_k<\delta\), its \(k\)-th coefficient for \(k\ge1\) is
\[
\int\prod_{j=1}^{k-1}(1-(t_j/t_{j+1})^\nu)\,dt_1\cdots dt_k
=\frac{\delta^k}{k}\prod_{j=1}^{k-1}\frac{\nu}{j(j+\nu)}
\le\frac{k(\nu\delta)^k}{\nu(k!)^2}.
\]
The identity follows by integrating the successive smallest variables; the factor from \(L\) itself is \(1\). Thus the logarithm of that series is at most \(2\sqrt{\nu\delta r}+O_\delta(\log(2+r))\) (bound \(\sum_{k\ge1}k u^k/(k!)^2\le \sqrt{u}\,e^{2\sqrt{u}}\)). At each fixed \(s\), \(\log S(s,r)/\sqrt r\to\ell_s\) by the interior result and (3). The lower bound \(y(L,r)\ge y(s,r)\) and \(\delta\downarrow0\) give the asserted type \(\ell_L\), which is finite for simple zeros at both ends.

If \(a'(L)=0\), choose \(s<L\) with \(|a'|\le\eta<1\) on \([s,L]\). In (4) use \(q_-=(1+\eta)^{-1}\), \(q_+=(1-\eta)^{-1}\); the last multiplier \((1+aR_r)/(1+2aR_r)\) lies in \([1/2,1]\). Each comparison now holds on *all* regular pieces of the tail for all \(r>0\), and (5) extends to \(x=L\) by continuity. If \(\ell_L<\infty\), divide the upper bound by \(\sqrt r\) and use \(R_r\le\sqrt{r/a}\), then let \(s\uparrow L\), with \(\eta\) bounded away from 1. The lower bound again follows by monotonicity and the interior limit. If \(\ell_L=\infty\), the integral \(A_r=\int_0^L R_r\) satisfies \(A_r/\sqrt r\to\infty\) by Fatou since \(R_r/\sqrt r\to a^{-1/2}\). The omitted entrance integral on \([0,s]\) and \(\log S(s,r)\) are \(O_s(\sqrt r)\). Divide the extended (5) by \(A_r\), then let \(\eta\downarrow0\). This proves (1) in the last case. For an odd \(2\pi\)-periodic \(C^2\) coefficient with \(a'(\pi)=0\), oddness about \(\pi\) implies \(a''(\pi)=0\), so the intrinsic length is indeed infinite; the proof did not require that additional consequence.

## 4. Exact endpoint orders and priority

If \(a(L-t)\sim c t^m\) with \(m>2\), (1) gives the precise equivalent
\[
\log y(L,r)\sim r^{1-1/m}\,c^{-1/m}
\int_0^\infty\frac{2\,du}{1+\sqrt{1+4u^m}}. \tag{6}
\]
Use \(t=(cr)^{-1/m}u\) on a fixed small tail; its transformed integrand is bounded by a constant times \(\min(1,u^{-m/2})\), while the regular-side entrance contributes \(O(\sqrt r)\). The example \(f(x)=\sin x(1+\cos x)/2\) has \(f'(0)=1\), positivity and all parity/periodicity assumptions, and \(f(\pi-t)\sim t^3/4\). Thus its entire endpoint order is exactly \(2/3\). More generally \(f_m(x)=\sin x\,|\cos(x/2)|^{m-1}\) has all the required \(C^2\) properties for every real \(m>2\), yielding every order in \((1/2,1)\). For instance the smooth flat coefficient \(f(x)=\sin x\,\exp(1-\sec^2(x/2))\) (extended by zero at odd multiples of \(\pi\)) has order \(1\) and
\(\log y(\pi,r)\sim 2r/\sqrt{\log r}\). Indeed \(t^2\log(1/a(\pi-t))\to4\), so \(R_r/r\) tends uniformly to \(1\) below \((2-\epsilon)/\sqrt{\log r}\); above \((2+\epsilon)/\sqrt{\log r}\) and within a small fixed tail, \(r a\ge r^\kappa\) for some \(\kappa>0\), giving a negligible contribution. Then squeeze the transition and let \(\epsilon\downarrow0\).

[Boulton–Levitin–Marletta, arXiv:0801.0172v2 §3, Remark 3.4 and Lemma 3.5](https://arxiv.org/html/0801.0172#S3), give order one half for the explicitly solvable examples and coefficients linear in both endpoint neighborhoods. Their general spectral results and their [2010 continuation, equation (1.2)](https://arxiv.org/html/1004.2355#S1) impose the extra condition \(f(x+\pi)=-f(x)\), which forces the final zero to be simple. The counterexample is to the literal broader problem sheet, not their narrower theorem. [Boulton–Marletta, arXiv:2310.13611v2 §§2, 5–6](https://arxiv.org/html/2310.13611#S2) treat the related regular outer endpoints \(f(\pm1)\ne0\), with analytic structure near the origin, via Bessel transmutation; this is important earlier overlap on interior/regular-endpoint growth, not the flat-exit law. The present result is the all-\(C^1\) logarithmic equivalent (1), including degenerate final zeros, not a new claim about earlier explicit Bessel cases.
