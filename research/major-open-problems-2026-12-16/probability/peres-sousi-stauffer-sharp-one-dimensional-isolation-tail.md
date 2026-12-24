# The exact one-dimensional Poisson Brownian isolation tail

Let points of a homogeneous Poisson process of intensity \(\lambda>0\) on \(\mathbb R\) move as independent Brownian motions with generator \(\Delta/2\). For \(a>0\), let \(T_{\mathrm{iso}}\) be the first time that no particle lies in \((-a,a)\). Then
\[
 \boxed{
 -\log P(T_{\mathrm{iso}}>t)
 \sim \frac{1}{2\sqrt2\,a}\,
       \sqrt{t}\,\log t\,\sqrt{\log\log t}.}
 \tag{1}
\]
All parameters are fixed as \(t\to\infty\). The leading constant does not depend on \(\lambda\).

This is a negative answer to the all-dimensional detection-order prediction in [Peres–Sousi–Stauffer, 2013, §5, p. 827, Eq. (5.2)](https://alea.impa.br/articles/v10/10-34.pdf#page=15), already in \(d=1\). Their [Theorems 1.1–1.2, p. 814](https://alea.impa.br/articles/v10/10-34.pdf#page=2) gave \(\exp(-C\sqrt t\log t\log\log t)\le P(T_{\mathrm{iso}}>t)\le\exp(-c\sqrt t)\). Detection by contrast has a \(\sqrt t\) exponent. We do not infer anything here about moving targets or their separate percolation and nonpercolation questions. The two mechanisms are an exact Brownian-bridge deconditioning bound and a stationary inward-drift Poisson tilt with an exact fractional-moment cost. The path-space Poisson association used for the latter is classical.

## 1. Upper bound on the survival probability

Fix a physical half-step \(h>0\), large but independent of \(t\), and set \(m=\lfloor t/(2h)\rfloor\). For every particle reveal its labelled Brownian positions at times \(0,2h,\ldots,2mh\). Conditional on this skeleton, the positions at the intermediate times \((2j+1)h\), \(0\le j<m\), are independent across both particles and intervals. For a single particle write \(X_j=X(2jh)\) and \(Y_j=(X_j+X_{j+1})/2\). Its conditional midpoint is normal with mean \(Y_j\) and variance \(h/2\). Define
\[
 p_h(y)=P(N(y,h/2)\in(-a,a)),\quad
 w_h(y)=-\log(1-p_h(y)),\quad b_h=\int_{\mathbb R}w_h(y)\,dy.
\]
These functions are bounded, integrable, and \(b_h\to2a\) as \(h\to\infty\): \(\int p_h=2a\), \(\sup p_h=O(a/\sqrt h)\), and \(p_h\le w_h\le p_h/(1-\sup p_h)\).

Write \(A_j=\sum_i w_h(Y_j^{(i)})\), \(A=\sum_{j<m}A_j\), which are finite almost surely by Campbell and translation invariance. The conditional probability that all \(m\) sampled midpoints are occupied is
\(\prod_{j<m}(1-e^{-A_j})\le\exp[-m e^{-A/m}]\) by Jensen. The conditional product can also be obtained by finite labelled truncation and monotone convergence. Full survival implies occupation of all sampled midpoints. In particular for fixed \(0<\varepsilon<1/2\),
\[
 P(T_{\mathrm{iso}}>t)
 \le \exp\{-m t^{-1/2+\varepsilon}\}
       +P(A\ge m(1/2-\varepsilon)\log t).                               \tag{2}
\]

Here is the bound on the Poisson exponential moment of \(A\), keeping the heat-kernel normalization. For \(\vartheta>0\), put \(\alpha=2h\vartheta\), \(g=e^{\alpha w_h}-1\), and \(b_\alpha=\int g=(1+o(1))\alpha b_h\) as \(\alpha\downarrow0\) with \(h\) fixed. By the exponential formula and expansion of the nonnegative product,
\[
 \log E e^{\alpha A}
 =\lambda\int\left[E_x\prod_{j<m}(1+g(Y_j))-1\right]dx.
\]
For \(i_1<\cdots<i_k\), conditioning backwards successively on the skeleton through \(X_{i_{k-1}+1}\), etc., gives
\[
 \int E_x\prod_{\ell=1}^{k}g(Y_{i_\ell})\,dx
 \le b_\alpha^k\prod_{\ell=2}^k K_{i_\ell-i_{\ell-1}},\quad
 K_j=[4\pi h(j-3/4)]^{-1/2}.
 \tag{3}
\]
In fact the future \(Y_{i+j}\) given the skeleton through \(X_{i+1}\) is normal around \(X_{i+1}\) with variance \(2h(j-3/4)\), including \(j=1\). Each integral uses the supremum of that density, and the first factor integrates to \(b_\alpha\) exactly under Lebesgue initial positions.

For a positive \(s\) such that \(b_\alpha\sum_{j\ge1}K_j e^{-sj}<1\), insert \(e^{sm}\prod_{\ell\ge2}e^{-s(i_\ell-i_{\ell-1})}\ge1\) and sum over all gaps. This gives
\[
 \log E e^{\alpha A}
 \le \frac{\lambda m b_\alpha e^{sm}}
              {1-b_\alpha\sum_{j\ge1}K_j e^{-sj}}.                       \tag{4}
\]
The shifted sum is asymptotic to \((4hs)^{-1/2}\) as \(s\downarrow0\), by the integral of \(x^{-1/2}e^{-sx}\). For fixed \(0<\eta<1\), choose
\[
 \vartheta=\frac{(1-\eta)\sqrt{2\log\log t}}{b_h\sqrt t},\qquad
 s=(1+\eta)b_\alpha^2/(4h).
\]
The denominator in (4) tends to \(1-(1+\eta)^{-1/2}>0\), and \(sm=[(1+\eta)(1-\eta)^2+o(1)]\log\log t\). Also \(m b_\alpha=O(\sqrt{t\log\log t})\). Since \((1+\eta)(1-\eta)^2<1\), (4) is \(o(\sqrt t\,\log t\,\sqrt{\log\log t})\). Exponential Markov in (2), and \(\alpha m\sim t\vartheta\), therefore prove
\[
 \liminf_{t\to\infty}\frac{-\log P(T_{\mathrm{iso}}>t)}
                 {\sqrt t\,\log t\,\sqrt{\log\log t}}
 \ \ge\ \frac{(1/2-\varepsilon)(1-\eta)\sqrt2}{b_h}.
\]
The first term of (2) is negligible at this speed. Let \(\varepsilon,\eta\downarrow0\) and \(h\uparrow\infty\) after taking the liminf.

## 2. Lower bound on the survival probability

Fix \(\varepsilon>0\), take horizon \(H=t+1\), and set
\[
 q=\sqrt{2\log\log t/t},\quad
 \pi_q(x)=q e^{-2q|x|},\quad N_0=\lambda/q,\quad
 N=\frac{(1/2+\varepsilon)\log t}{2a q}.
\]
Thin the original Poisson cloud to initial intensity \(N_0\pi_q(x)\,dx\), which is at most \(\lambda\,dx\). The thinned cloud alone suffices for a lower bound. Let \(P_0\) be its finite marked Poisson law on \([0,H]\), with Brownian marks. Let \(Q\) instead have Poisson mean \(N\), the same initial probability density \(\pi_q\), and independent marks solving
\[
 dX_s=dW_s-q\,\operatorname{sgn}(X_s)\,ds .
\]
This regular one-dimensional diffusion is stationary at \(\pi_q\): its integrable speed density is proportional to \(\exp(2\int_0^x -q\operatorname{sgn}(y)\,dy)\), and the scale function diverges at both ends; equivalently the generator is in divergence form \((2\pi_q)^{-1}(\pi_q f')'\). Existence and uniqueness in law also follow from bounded-drift Girsanov and its inverse. Each tilted mark is started at this stationary law.

Let \(E\) be the finite intersection of events that at least one mark stays strictly in \((-a,a)\) throughout a given subinterval of a deterministic partition of \([0,H]\) into intervals of length at most \(\ell=(\log t)^{-2}\). On \(E\) the original cloud is nonisolated through time \(H>t\). For a specific subinterval a tilted mark has probability at least \((2a-o(1))q\) to serve it, uniformly: start in \((-a+\ell^{1/4},a-\ell^{1/4})\), which has stationary probability \((2a-o(1))q\), and constrain Brownian oscillation plus drift displacement on that subinterval to be smaller than \(\ell^{1/4}\). Conditional probability of that displacement event tends to one uniformly in the initial point by the Brownian maximal bound and the deterministic drift bound \(q\ell\). Thus the Poisson probability of failing the individual subinterval is at most \(t^{-1/2-\varepsilon/2}\) for \(t\) large. The subinterval events are increasing on the Poisson space of whole trajectories, so their intersection is bounded below by the product of those probabilities. In particular
\[
 -\log Q(E)=O(t^{1/2-\varepsilon/2}\log^2t).
 \tag{5}
\]
No independence in time is being used here. If desired, Poisson association in this finite collection follows directly by splitting the path space according to the subset of intervals served: the counts in its finitely many disjoint cells are independent.

Let \(D\) be the tilted single-mark likelihood relative to its Brownian law with the same initial distribution. For any \(p>1\), bounded-drift Girsanov and the fact that Brownian motion spends zero Lebesgue time at 0 give
\[
 E_{P_0,\mathrm{one}}D^p=e^{p(p-1)q^2H/2}.
\]
Indeed the stochastic exponential with coefficient \(p\) has expectation one, and the total squared drift is \(q^2H\) almost surely. The likelihood of the whole finite marked Poisson cloud is \(L=e^{N_0-N}(N/N_0)^K\prod_{i=1}^{K}D_i\), with \(K\) the count. Consequently
\[
 \log E_{P_0}L^{1+\delta}
  =N\big[\exp\{\delta\log(N/N_0)+(1+\delta)\delta q^2H/2\}
                 -1-\delta\big]+\delta N_0 .
 \tag{6}
\]
Hölder gives
\[
 -\log P_0(E)
 \le \frac{1+\delta}{\delta}[-\log Q(E)]
        +\frac{\log E_{P_0}L^{1+\delta}}{\delta}.
 \tag{7}
\]
Take \(\delta=(\log\log t)^{-2}\). Equation (5) divided by \(\delta\) is negligible on the scale of (1). In (6),
\(\log(N/N_0)=\log\log t+O(1)\), \(q^2H/2=(1+o(1))\log\log t\), and the argument of the exponential is \(o(1)\). Hence the second term of (7) is \((2+o(1))N\log\log t\), giving
\[
 \limsup_{t\to\infty}\frac{-\log P(T_{\mathrm{iso}}>t)}
                 {\sqrt t\,\log t\,\sqrt{\log\log t}}
 \ \le\ \frac{1/2+\varepsilon}{\sqrt2\,a}.
\]
Let \(\varepsilon\downarrow0\) and combine the bounds. All sufficient events use strict inside occupation and cover a larger horizon, whereas all necessary events use isolated deterministic times, so either convention for boundary detection gives the same asymptotic.