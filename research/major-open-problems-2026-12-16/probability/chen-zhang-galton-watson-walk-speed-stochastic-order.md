# Simple-random-walk speed on a Galton–Watson tree is strictly increasing in progeny order

Research draft, 19 December 2026.

**Theorem.** For two distinct finite-mean supercritical offspring laws, usual first-order stochastic domination of one progeny number over the other gives strictly larger simple-random-walk speed on the surviving Galton–Watson tree. Leaves are allowed. In particular, for every supercritical Galton–Watson progeny law of mean \(m>1\), the simple-random-walk speed on the root's infinite Bernoulli bond-percolation cluster strictly increases with bond retention \(p\in(1/m,1]\), without any extra generating-function condition. Neither direction holds if first-order domination is replaced by equal-mean convex order.

**Scope and priority.** [Chen–Zhang (2007), Theorem 3 and §2](https://arxiv.org/pdf/math/0503610), DOI [10.1007/s10114-007-0975-z](https://doi.org/10.1007/s10114-007-0975-z), proved the retention statement under a monotonicity hypothesis on \((1-s)F'(s)/(1-F(s))\) and obtained it for regular trees and several distributional families. Their general transitive-graph Question A is not answered here. The exact escape formula used below is prior, from [Lyons–Pemantle–Peres (1995)](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/ergodic-theory-on-galtonwatson-trees-speed-of-random-walk-and-dimension-of-harmonic-measure/AA7D1236D90DC1CB8B46169F66DCC24F), directly stated in [Lyons–Peres §17.3 following (17.5)](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf#page=588). For leafless laws, dominance at zero bias follows immediately from the usual \(\mathbb E[(\xi-1)/(\xi+1)]\) formula. The new comparison handles the change in conditioning on survival when leaves are present. This is not the distinct conjecture of monotonicity in the walk's bias, nor a positive-bias progeny comparison. A focused literature search found no matching all-progeny zero-bias improvement of Chen–Zhang.

## 1. Stochastic order

For a progeny generating function \(F\), let \(q<1\) be its extinction probability. The cited formula can be written
\[
v(F)=\sum_{k\ge0}p_k\frac{k-1}{k+1}\frac{1-q^{k+1}}{1-q^2}
=1-\frac{2M}{1+q},\qquad M=\frac{1}{1-q}\int_q^1 F(s)\,ds.
\tag{1}
\]
Indeed \(F(q)=q\), and \((1-q^{k+1})/(k+1)=\int_q^1 s^k\,ds\). Convexity, or (1), gives the useful tangent bound
\[
0\le \frac{v(F)}{1-F'(q)}\le \frac{1-q}{1+q},
\quad\text{since }M\ge q+\tfrac12(1-q)F'(q).
\tag{2}
\]
For \(q>0\), \(F'(q)<1\) by strict convexity; positivity of \(v\) also follows from the strict trapezoid inequality \(2M<1+q\) on the same interval. Equation (1) is continuous in any linear interpolation of two supercritical laws, including a leafless endpoint: the extinction roots are bounded away from 1 by the smaller of the two means' supercriticality (more directly take \(r<1\) with both \(F_i(r)<r\)); any limit root below 1 must be the unique root below 1. Integration is continuous by bounded convergence.

Let \(F_0,F_1\) be the smaller and larger progeny laws, and set \(F_\theta=(1-\theta)F_0+\theta F_1\). If at least one law has leaves, \(q(\theta)>0\) for \(0<\theta<1\). Write \(h=F_0-F_1\). Usual stochastic order says exactly that \(h(s)=(1-s)G(s)\) with \(G(s)=\sum_{j\ge0}(\mathbb P(\xi_1>j)-\mathbb P(\xi_0>j))s^j\) having nonnegative coefficients. For \(0<s<1\), \(G(s)>0\) since the laws differ; it is nondecreasing. Thus
\[
\int_q^1 h(s)\,ds\ge h(q)\frac{1-q}{2}.
\tag{3}
\]
Along any smooth perturbation with \(\partial_\theta F_\theta=H\), implicit differentiation at \(q\) gives \(q'=H(q)/(1-F'(q))\), and differentiating (1) yields
\[
\frac{d}{d\theta}v(F_\theta)
=-\frac{2}{(1-q)(1+q)}
\left[\int_q^1 H(s)\,ds-q'qv(F_\theta)\right].
\tag{4}
\]
With \(H=-h\), (2)–(3) give \(v'(\theta)\ge h(q)(1-q)/(1+q)^2>0\). Continuity at the endpoints proves strict comparison. If both laws are leafless, \(q=0\) everywhere and the strict comparison follows by integrating \(h>0\) in (1). In fact the proof only needs nonnegativity and monotonicity of \(h(s)/(1-s)\), an analytic comparison weaker than coefficientwise nonnegativity.

Under bond retention \(p\) the progeny number becomes \(\operatorname{Bin}(\xi,p)\) under the unconditioned law, and the original question conditions precisely on survival of this thinned Galton–Watson law. Increasing \(p\) strictly increases the thinned law in stochastic order, proving the all-progeny retention result from the theorem. Alternatively, if \(z=1-p+p q\), then the Chen–Zhang parametrization is \(p=(1-z)/(1-F(z))\) decreasing in \(z\), and \(v=1-2(1-z)^{-1}\int_z^1 F(s)ds/(1+F(z))\). The derivative numerator of the expression being subtracted, after positive factors, is \(M_z(1+F(z)-A)-F(z)(1+F(z))\) with \(A=(1-z)F'(z)\), \(M_z=(1-z)^{-1}\int_z^1 F\). The tangent bound \(M_z\ge F(z)+A/2\) makes that numerator at least \(A(1-F(z)-A)/2>0\) for \(0<z<1\). At the percolation threshold \(p\downarrow1/m\), \(z\uparrow1\) and this formula gives \(v\to0\). In the finite second factorial moment case, its leading equivalent is
\[
v(p)\sim \frac{m^4}{3 F''(1)}(p-1/m)^2:
\]
writing \(x=1-z\), one has \(F(1-x)=1-mx+\tfrac12 F''(1)x^2+o(x^2)\), \(p-1/m\sim F''(1)x/(2m^2)\), and \(v\sim F''(1)x^2/12\). This last calculation is a direct consequence of the prior formula, not a second monotonicity theorem.

## 2. Convex-order obstruction with finite support

Fix \(q\in(1/2,1)\), \(0<c<1-q\). For large integers \(N\ge3\) take the progeny pgf
\[
F_N(s)=a_N+b_Ns+cs^N,\qquad
a_N=\frac{c(q-q^N)}{1-q},\qquad b_N=1-a_N-c.
\]
These have strictly positive masses at \(0,1,N\), finite mean \(>1\) for large \(N\), and extinction root exactly \(q\) by strict convexity and \(F_N(q)=q\). Let \(F_{N,\varepsilon}=F_N+\varepsilon(1-s)^2\) for \(0<\varepsilon<b_N/2\), a mean-preserving spread taking mass \(2\varepsilon\) from progeny 1 and moving \(\varepsilon\) to each of 0 and 2. In (4) with \(H=(1-s)^2\), the derivative at zero is positive exactly when
\[
\frac{qv(F_N)}{1-F_N'(q)}>\frac{1-q}{3}.
\]
As \(N\to\infty\), \(v(F_N)\to c/(1+q)\) and \(1-F_N'(q)\to c/(1-q)\) by (1) (the monomial's integral is at most \(c/(N+1)\)). The ratio tends to \(q(1-q)/(1+q)>(1-q)/3\). Thus a sufficiently small mean-preserving spread **increases** speed for every sufficiently large \(N\). It strictly **decreases** speed instead when spreading a constant progeny 2 to a symmetric pair 1 and 3, since both laws are leafless and \((k-1)/(k+1)\) is strictly concave. [Lyons–Peres, §17.3, PDF p. 589](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf#page=589) already give a different same-mean spread that decreases speed. This shows why ordinary stochastic dominance, not convex ordering, governs the general comparison above.
