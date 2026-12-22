# Birth-and-assassination: exact total-progeny tails with exponential service

In the birth-and-assassination process begun with one individual, let \(N\) count all individuals ever born, including that root. The delay from the parent's death to each individual's death has independent mean-one exponential law. At every \(0<\lambda<1/4\) there is a constant \(0<C_\lambda<\infty\) such that
\[
  \mathbb P_\lambda(N>n)\sim C_\lambda n^{-\kappa_\lambda},
  \qquad
  \kappa_\lambda=\frac{1+\sqrt{1-4\lambda}}{1-\sqrt{1-4\lambda}}.        \tag{1}
\]
This includes integer values of \(\kappa_\lambda\); at those resonances the generating function has a logarithmic term but the tail has no extra logarithmic factor. At the critical rate,
\[
                     \mathbb P_{1/4}(N>n)\sim \frac{2}{n(\log n)^2}.     \tag{2}
\]
These are the exponential-service cases of the remaining total-progeny equivalents proposed in [Kortchemski 2015 online/2016 journal, §3 last paragraph, PDF p. 18](https://igor-kortchemski.perso.math.cnrs.fr/articles/preypredatortree.pdf#page=18); the [December 2013 preprint, PDF p. 13](https://arxiv.org/pdf/1312.4933v1#page=13) already raises this direction. We use [Bordenave 2008, Theorems 2–3](https://arxiv.org/pdf/0801.4499#page=3) for the exact moment threshold and first moment. His §2.1 gives the mixed Poisson recursion, and [Bordenave 2014, §2](https://arxiv.org/pdf/1210.2883#page=8) derives the corresponding phase equation for survival forever. Neither result evaluates these tails. [Aïdékon–Hu–Zindy](https://arxiv.org/abs/1102.5536) give the related total-progeny asymptotics for killed branching random walks under their reproduction hypotheses; Kortchemski notes the obstruction to applying them directly to the countably infinite underlying family in this process. This note does not handle nonexponential service. The [high-generation theorem](../s0284-chase-escape-generation-survival/PROOF.md) and [calendar-time crossover](../s0284-chase-escape-generation-survival/aldous-bandyopadhyay-birth-assassination-calendar-crossover.md) treat different observables in the same project.

## 1. One orbit parametrizes the probability generating function

Let \(N_t\) be the total count with a fictional parent of the root dying at time \(t\), so the root's actual death is at \(t+S\). Write \(f_s(t)=\mathbb E[s^{N_t}]\) and define
\[
       g_s(t)=s\exp\!\left(\lambda\int_0^t(f_s(v)-1)\,dv\right),
                   \qquad 0<s<1.
\]
Condition on the death time and use the Poisson formula: if the actual root death occurs at \(b\), a child born at age \(y\le b\) contributes an independent tree with fictional delay \(b-y\). Thus
\[
 f_s(t)=e^t\int_t^\infty g_s(v)e^{-v}\,dv,\qquad
                f_s'=f_s-g_s,\qquad g_s'=\lambda(f_s-1)g_s .
\]
This holds with the usual zero value for \(s^\infty\). In fact \(N\) is finite throughout the asserted parameter range, by the known first moment. Since \(0\le f_s(t)\le s<1\), \(g_s(t)\) strictly decreases from \(s\) to zero, and \(f_s(t)\to0\). Use \(g\) itself as independent variable. Any two solutions written as functions \(f_i(g)\) satisfy for their difference \(z=f_1-f_2\)
\[
                     z'(g)=\frac{g-1}{\lambda g(f_1(g)-1)(f_2(g)-1)}z(g).
\]
The coefficient is asymptotic to \(-1/(\lambda g)\) as \(g\downarrow0\); any nonzero difference would become unbounded there. Thus they define one orbit on \(0<g<1\), and its value at \(g=s\) is \(G(s)=\mathbb E[s^N]\).

Put \(x=-\log g\), and use a time parameter \(\tau\) along this orbit. Its equations are \(x'=\lambda(1-f)>0\) and
\[
                       x''=x'-\lambda(1-e^{-x}),                       \tag{3}
\]
where primes in (3) are time derivatives. The orbit runs from \(x=0\) at \(\tau=-\infty\) to \(x=+\infty\) at \(\tau=+\infty\). At the lower end \(f\to1\), and reaching \((f,g)=(1,1)\) at a finite time is impossible by ODE uniqueness. At the upper end \(x'\le\lambda\) also prevents a finite blowup. With
\[
       r(x)=x'/x,\qquad J(s)=\frac{1-G(s)}{1-s}
                                 =\sum_{n\ge0}\mathbb P(N>n)s^n ,
\]
the exact identity and boundary value are
\[
 J(s)=\frac{1}{\lambda}\frac{x}{1-e^{-x}}r(x),\quad x=-\log s,\qquad
 \lim_{x\downarrow0}r(x)=\lambda\mathbb EN=\frac{1-\sqrt{1-4\lambda}}2 .  \tag{4}
\]

## 2. Critical double root

At \(\lambda=1/4\) put \(y(\tau)=e^{-\tau/2}x(\tau)\). Then (3) yields
\[
       y''(\tau)=\tfrac14 e^{-\tau/2}\big(x(\tau)-1+e^{-x(\tau)}\big)>0 .
\]
By (4), for any fixed \(1/4<c<1/2\) one has \(x(\tau)=O(e^{c\tau})\) as \(\tau\to-\infty\), by integrating \(x'/x\ge c\) backward. Hence \(y''=O(e^{(2c-1/2)\tau})\) there. At \(+\infty\), \(x\) grows at most linearly, so \(y'(+\infty)=0\) and \(y''\) is integrable. Thus as \(\tau\to-\infty\),
\[
        y'=-A+O(e^{\eta\tau}),\qquad y=-A\tau+B+O(e^{\eta\tau}),
        \qquad A=\int_{\mathbb R}y''(\tau)\,d\tau>0
\]
for some \(\eta>0\). In particular \(\tau\sim 2\log x\), and
\[
 \frac{d}{d\tau}r(x(\tau))
      =\frac{d}{d\tau}\left(\frac12+\frac{y'}y\right)
      \sim-\frac{1}{\tau^2},\qquad
 \frac{d r}{dx}\sim-\frac{2}{x\tau^2}.
\]
Differentiate (4), with \(dx/ds=-1/s\); the analytic prefactor \(x/(1-e^{-x})\) tends to one and has bounded derivative. The result is
\[
                       J'(s)\sim\frac{2}{(1-s)\log^2(1/(1-s))}.          \tag{5}
\]
Nonnegative coefficients and the power-series Karamata theorem give \(\sum_{k\le n} k\mathbb P(N>k)\sim 2n/(\log n)^2\). Since the tail is decreasing, compare the sums on \([n,(1+\epsilon)n]\) and \([(1-\epsilon)n,n]\) to the tail at \(n\) times the sum of their weights. Letting \(\epsilon\downarrow0\) proves (2).

## 3. Subcritical simple roots, including all resonances

Put \(\alpha=(1-\sqrt{1-4\lambda})/2\), \(\beta=1-\alpha\), \(\kappa=\beta/\alpha\), and \(\nu=\kappa-1>0\). With \(D=x\,d/dx\), (3) becomes
\[
     D r=F(x,r):=1-r-\frac{\lambda}{r}\frac{1-e^{-x}}{x},\qquad
            F(0,\alpha)=0,\quad F_r(0,\alpha)=\nu.              \tag{6}
\]
Here \(F\) is analytic near \((0,\alpha)\), and \(r\to\alpha\) by (4).

If \(\kappa\) is not an integer, let \(m=\lfloor\kappa\rfloor\) and recursively choose a polynomial \(P(x)=\alpha+\cdots\) through degree \(m\) making \(e(x)=F(x,P)-DP=O(x^{m+1})\). Indeed the degree-\(j\) coefficient is linear in the new coefficient with multiplier \(\nu-j\ne0\). If \(\kappa=m\) is an integer, choose \(P\) through degree \(m-2\), giving \(e(x)=\Gamma x^\nu+O(x^{\nu+1})\). In either case \(z=r-P\) obeys
\[
                  Dz=a(x,z)z+e(x),\qquad a(0,0)=\nu,
\]
with \(a\) analytic. Because \(z\to0\), for each small \(\epsilon>0\) the backward integrating factor is at most \((x/t)^{\nu-\epsilon}\) for \(0<x\le t\) near zero; integrating gives \(z=O(x^{\nu-\epsilon})\) in both cases. In particular \(a(x,z)-\nu=O(x^{\eta_0})\) for some \(\eta_0>0\). Set
\[
 H(x)=\exp\!\left(\int_0^x\frac{a(t,z(t))-\nu}{t}\,dt\right)
           =1+O(x^{\eta_0}).
\]
Then \((z/(x^\nu H))'=e(x)/(x^{\nu+1}H)\), with the derivative now in \(x\). Integrating gives
\[
\begin{array}{ll}
 z=Cx^\nu+O(x^{\nu+\eta}) & (\kappa\notin\mathbb Z),\\[1mm]
 z=x^\nu(\Gamma\log x+C)+O(x^{\nu+\eta}) &(\kappa\in\mathbb Z),
\end{array}                                                        \tag{7}
\]
for some \(\eta>0\), decreased to absorb the logarithmic error in the second case. These errors retain their orders under every fixed number of Euler derivatives, after a possible fixed decrease of \(\eta\): write \(T=x^{-\nu}z\), use \(DT=(a(x,x^\nu T)-\nu)T+x^{-\nu}e(x)\), and differentiate inductively. The derivatives of \(a-\nu\) contain \(x\) or \(x^\nu\) times powers of \(T\) and its already bounded or logarithmic derivatives; they are \(O(x^{\eta_1})\) for any sufficiently small \(\eta_1>0\). The derivative of the analytic forcing term has the same power order as that term, except that in the resonant case its constant \(\Gamma\) vanishes after one derivative. Thus \(D^j(T-C)\), or \(D^j(T-\Gamma\log x-C)\), is \(O(x^\eta)\) for any fixed \(j\ge0\), choosing \(\eta\) small. Ordinary derivatives follow by \(\partial_x^j=x^{-j}D(D-1)\cdots(D-j+1)\).

In the nonintegral case \(C\ne0\): if zero, integrate the exact equation with zero integration constant for \(z/(x^\nu H)\) to get \(z=O(x^{m+1})\), so \(G(s)=1-xr(x)/\lambda\) has a polynomial expansion through order \(m+1>\kappa\) at \(s=1\). This would give \(\mathbb EN^{m+1}<\infty\), contradicting Bordenave's exact moment threshold. In the integer case \(\Gamma\ne0\): if zero, (7) gives a polynomial expansion of \(G\) through order \(m\), contrary to the divergence of precisely the \(m\)-th moment at \(\lambda=m/(m+1)^2\) in Bordenave's Theorem 3(i). Here the elementary implication from a polynomial expansion to a moment is justified without differentiating an uncontrolled error: the \(j\)-th finite difference of \(G\) from \(1-jh\) to 1, divided by \(h^j\), is bounded by the expansion. Expand the power series and apply Fatou to the nonnegative finite differences of each monomial; the limit of each term is its falling factorial of order \(j\).

Finally apply (7) and its derivative bounds to (4). The factor \(x/(1-e^{-x})\) is analytic at zero with value one, and \(x=-\log s=(1-s)(1+O(1-s))\). The singular part of \(J^{(m)}(s)\) is a nonzero constant \(K\) times \((1-s)^{\kappa-m-1}\), including exponent \(-1\) in the integer case. Indeed the ordinary \(m\)-th derivative of \(x^\nu\) has multiplier \(\nu(\nu-1)\cdots(\nu-m+1)\ne0\) in the noninteger case; that of \(x^{m-1}\log x\) is \((m-1)!/x\) in the integer case. All analytic terms are bounded and the differentiated errors are of smaller order. The sign of \(K\) is positive because \(J^{(m)}\) has nonnegative coefficients. For \(a=m+1-\kappa>0\), Karamata gives
\[
       \sum_{j\le n}(j)_m\,\mathbb P(N>j)\sim \frac{K}{\Gamma(a+1)}\,n^a .
\]
Using the same two short-interval monotonicity bounds as in Section 2, now with weight \((j)_m\), gives \(\mathbb P(N>n)\sim K n^{-\kappa}/\Gamma(a)\). This proves (1), with a positive finite constant also at every integer resonance.
