# Finite-size crossover for the stopped-walk Metropolis sampler on expanders

Research manuscript, 15 December 2026. Companion to [the sharp size-uniform envelope](PROOF.md). The finite-size statement is for the right gap only.

## Theorem

Fix constants \(d\ge2,\gamma\in(0,1),\ell>0,U<\infty\). Let \(P\) be a finite irreducible reversible proposal on \(n\ge2\) states with stationary law \(\pi\). Assume:

- every positive off-diagonal transition probability is at least \(1/d\);
- the right spectral gap of \(Q=(I+P)/2\) is at least \(\gamma\);
- \(\ell/n\le\pi_x\le U/n\) at all states.

Start the proposal walk at any \(o\), stop at independent geometric time \(T\) with \(\mathbb P(T=k)=p(1-p)^k\) for \(k\ge0\), then form the Metropolis–Hastings chain \(M\) with stationary law \(\mu=\mathcal L_o(X_T)\) and proposal \(P\), as in [the main note](PROOF.md). Uniformly over these graphs, roots, and \(0<p<1\), its right relaxation satisfies
\[
 \boxed{\displaystyle
 \frac{1}{1-\lambda_2(M)}
 \ \asymp_{d,\gamma,\ell,U}\quad
 1+\min\bigl\{p^{-2},\,\log^2(1+np)\bigr\}.}
 \tag{1}
\]
In particular this holds on every fixed-degree regular expander family, including bipartite expanders and not assuming high girth. This gives an all-\(p\) quantitative version of the upper-bound question in [Aldous, March 2009, last item](https://www.stat.berkeley.edu/~aldous/Research/OP/cayley.html). The constants in (1) are not asserted to be sharp.

[Ferudun, October 2026, Corollary 1.5](https://eulersolve.org/papers/amr-096-0008/paper.pdf?v=c5507e4880c4#page=4) (see also [Remark 7.1](https://eulersolve.org/papers/amr-096-0008/paper.pdf?v=c5507e4880c4#page=15)) already obtains a \((\log n)^2\) lower bound for the supremum over \(p\) on bounded-degree Cayley and more generally vertex-transitive expanders with a two-sided spectral gap away from the possible eigenvalues $\pm1$, by choosing one \(p\) on that scale. In the overlap that lower bound is not new. The claims here are the matching upper bound and the full finite-size dependence on \(p\), without the extra condition on negative proposal eigenvalues. There is no analogous size cap asserted for absolute relaxation: for a fixed bipartite proposal \(M\to P\) as \(p\downarrow0\), and the negative eigenvalue then approaches \(-1\).

## 1. Lazifying the proposal without changing the stopped law

Let \(\eta=p/(2-p)\) and \(\rho=1-\eta=2(1-p)/(2-p)\). In particular \(p/2\le\eta\le p\). Directly,
\[
 I-\rho Q=\frac{I-(1-p)P}{2-p},\qquad
 \mu=\eta\sum_{k\ge0}\rho^k\delta_o Q^k .
 \tag{2}
\]
Metropolizing \(Q\) for this \(\mu\) gives \(M_Q=(I+M)/2\). Write
\(\mathcal E_{M_Q}(f)=\sum_{\{x,y\}}\pi_xQ(x,y)\min(u_x,u_y)(f(x)-f(y))^2\), where \(u_x=\mu_x/\pi_x\). Thus \(\mathcal E_{M_Q}=\mathcal E_M/2\).

The lazy proposal has no negative eigenvalues. Its \(L^2(\pi)\) spectral estimate, tested on the two point masses, is
\[
 \left|\frac{Q^k(x,y)}{\pi_y}-1\right|
 \le \frac{(1-\gamma)^k}{\sqrt{\pi_x\pi_y}} .
 \tag{3}
\]
For example the right side follows by contracting the centered densities \(\mathbf1_{\{x\}}/\pi_x-1\) and \(\mathbf1_{\{y\}}/\pi_y-1\), whose \(L^2(\pi)\) norms are at most \(\pi_x^{-1/2}\) and \(\pi_y^{-1/2}\). In particular
\[
 Q^k(o,x)\le C_{\ell,U}\bigl(n^{-1}+e^{-\gamma k}\bigr)
 \quad\text{for all }k\ge0.
 \tag{4}
\]

## 2. Upper bound

From (2)–(3),
\[
 \left\|\frac{\mu Q^m}{\pi}-1\right\|_{\infty}
 \le \frac{n\eta}{\ell\gamma}e^{-\gamma m}.
\]
Take \(m=\max\bigl\{0,\lceil\gamma^{-1}\log(2n\eta/(\ell\gamma))\rceil\bigr\}\), and put \(\nu=\mu Q^m\). Then
\[
 \tfrac12\pi\le\nu\le\tfrac32\pi,\qquad
 m\le C_{\ell,\gamma}\bigl(1+\log(1+np)\bigr).
 \tag{5}
\]
Also \(\mu Q^j\le \rho^{-j}\mu\) pointwise for every integer \(j\ge0\), by keeping just the length-\(\ge j\) part of (2).

First suppose that \(m=0\) or \(\eta m\le1/2\). In the latter case with \(m\ge1\), \(\eta\le1/2\), \(\rho^{-m}\le e\), and \(\mu\ge\rho^m\nu\ge(2e)^{-1}\pi\); for \(m=0\) this last comparison is even immediate with \(1/2\). Consequently \(\mathcal E_Q(f)\le2e\mathcal E_{M_Q}(f)\).

For \(m\ge1\), run \(Q\) from \(X_0\sim\mu\) for \(m\) steps. Its final law is \(\nu\). A path Cauchy–Schwarz bound and the occupation comparison give
\[
 \mathbb E[(f(X_0)-f(X_m))^2]
 \le m\sum_{j=0}^{m-1}\sum_{x,y}(\mu Q^j)_x Q(x,y)(f(x)-f(y))^2
 \le e m^2\sum_{x,y}\mu_x Q(x,y)(f(x)-f(y))^2 .
 \tag{6}
\]
For every off-diagonal proposal edge, (2) gives \(u_y\ge\rho Q(y,x)u_x\ge(\rho/(2d))u_x\), and the same with \(x,y\) reversed. The sum of the two oriented weights in (6) is therefore at most \((1+2d/\rho)\pi_xQ(x,y)\min(u_x,u_y)\), by reversibility. As \(\rho\ge1/2\) in this branch, (6) is at most \(C d m^2\mathcal E_{M_Q}(f)\). For \(m=0\) the difference is zero.

Using the constant \(\pi f\) in the variance bound and then (5),
\[
 \begin{split}
 \operatorname{Var}_\mu f
 &\le 2\mathbb E[(f(X_0)-f(X_m))^2]
      +2\mathbb E_\nu[(f-\pi f)^2]\\
 &\le C d m^2\mathcal E_{M_Q}(f)+3\operatorname{Var}_\pi f
 \le C(d m^2+\gamma^{-1})\mathcal E_{M_Q}(f).
 \end{split}
 \tag{7}
\]
Thus this branch gives an upper bound \(C_{d,\ell,\gamma}(1+\log^2(1+np))\) for the right relaxation of \(M\).

For all \(p\) the [sharp universal bound](PROOF.md) gives \(\tau_+(M)\le4d p^{-2}\). Indeed that result uses \(b\in(0,1)\) with \(p=(1-b)(d-1-b)/(d-1+b^2)\le1-b\), so \(1-\sqrt b\ge p/2\). If \(m\ge1\) and \(\eta m>1/2\), then \(p^{-1}\le\eta^{-1}<2m\), and by (5) the universal estimate is already bounded by \(C_{d,\ell,\gamma}(1+\log^2(1+np))\). Combining the two upper bounds proves the upper half of (1).

## 3. Lower bound by a localized radial tent

Use graph distance from \(o\) in the undirected off-diagonal support graph. Its maximum degree is at most \(d\), so for the ball \(B_R\) of integer radius \(R\) about \(o\) we have \(|B_R|\le C_d d^R\). We will use \(R=\lfloor c\min(p^{-1},\log(1+np))\rfloor\) for a sufficiently small constant \(c>0\) depending only on the fixed parameters. Proving \(\tau_+(M)\gtrsim R^2\) when \(R\) is larger than a fixed constant suffices: otherwise the right side of (1) is bounded by a constant and \(\tau_+(M)\ge1/2\) holds for any stochastic reversible kernel.

Assume \(R\) exceeds that fixed constant, so in particular \(np\ge1\) and \(pR\le c\). Choose \(c\log d\le1/2\). Then \(d^R\le(1+np)^{1/2}\le2np\). Fix \(C_0\) with \(\gamma C_0>\log d+1\). Sum (2) for the ball probability; the terms with \(k<\lceil C_0R\rceil\) are bounded by \(\eta\lceil C_0R\rceil\); those with larger \(k\) are bounded using (4). This yields
\[
 \mu(B_R)\le C\left(\eta(R+1)+\frac{d^R}{n}
                     +\eta d^R e^{-\gamma C_0R}\right)
              \le C' pR .
 \tag{8}
\]
The constants can be kept fixed while decreasing \(c\) under \(c\log d\le1/2\). We take \(c\) small enough that the last bound is at most \(1/2\).

To lower-bound mass in an interior range of distances, choose a fixed \(a_0\in(0,1/8)\) with \(a_0\log d<\gamma/16\). For \(\lceil R/4\rceil\le k\le\lfloor R/2\rfloor\), step lengths give \(\operatorname{dist}(o,X_k)\le R/2\) deterministically under \(Q\). By (4),
\[
 Q^k(o,B_{\lfloor a_0R\rfloor})
 \le C d^{a_0R}\bigl(n^{-1}+e^{-\gamma R/4}\bigr)
 \le \tfrac12
 \tag{9}
\]
for all large enough \(R\). For the last inequality, the exponential term decays by the choice of \(a_0\); the other term decays because \(R\le c\log(1+np)\le 2c\log n\) and \(c\) is small, so \(d^{a_0R}/n\le\exp((a_0\log d-1/(2c))R)\). Thus each \(k\) in this range assigns probability at least \(1/2\) to \(a_0R<\operatorname{dist}(o,X_k)\le R/2\). The geometric mass of that time range is at least \(c' pR\): there are at least \(c''R\) indices, \(\eta\ge p/2\), and \((1-\eta)^k\) is bounded below uniformly by \(pR\le c\) and \(\eta\le1/2\). Integrating over the stopping time gives \(\mu\)-mass at least \(c'''pR\) in the distance range.

Use the test \(f(x)=\max\{0,\min(k,R-k)\}\) for \(k=\operatorname{dist}(o,x)\). It is \(1\)-Lipschitz on edges, supported in \(B_{R-1}\) (and zero at \(o\)), and is at least \(a_0R\) in the range just considered. Consequently its second moment is at least a constant times \(pR^3\). From (8) the support has mass at most \(1/2\), so \((\mu f)^2\le \tfrac12\mu(f^2)\) and \(\operatorname{Var}_\mu f\gtrsim pR^3\). Finally every edge with different test values has an endpoint in the support, and the sum of Metropolis conductances of such edges is bounded by \(\mu(B_R)\): assign each edge to one of its endpoints in the ball and use that its conductance is \(\mu_x M(x,y)\le\mu_xP(x,y)\) at that endpoint. It follows by the Lipschitz bound that \(\mathcal E_M(f)\le\mu(B_R)\lesssim pR\). The Rayleigh quotient is at most \(C/R^2\), proving the lower half of (1).

## 4. Scope

For example, the earlier known \((\log n)^2\) lower at \(p\) of order \(1/\log n\) is now matched from above, and for a single fixed family the whole range is controlled: the size term is bounded when \(np\) is bounded, and the universal \(p^{-2}\) order takes over when \(p^{-1}\) is the smaller scale. This is not a single-graph exact spectral formula, nor an exact finite-size leading coefficient. The proof uses no tree neighborhood or girth lower bound, only the support degree bound, the proposal spectral gap after lazification, and comparability of \(\pi\) to uniform.
