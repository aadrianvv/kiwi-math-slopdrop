# Stationary fluctuation and curvature–noise bias for strictly active projected SGD

Research draft, 18 December 2026; independently checked within the project, not externally refereed. In their [2019 open-problem note, printed p. 309, item 3](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0046#page=3), Pasupathy–Honnappa–Hunter ask about the constrained/nonsmooth fluctuation term when the gradient at the minimizer is nonzero. Here we compute the stationary leading fluctuation and the complete first-order stationary mean for a smooth strictly active boundary and additive bounded iid gradient errors. We do not address the adaptive stopping rule, iteration-to-stationarity estimates, weak activity, corners, or general oracle noise.

## 1. Statement

In orthonormal coordinates write \(X=(u,v)\in\mathbb R^p\times\mathbb R\). Let \(K\) be closed convex and agree in a neighborhood of \(0\) with \(v\ge g(u)\), where \(g\) is \(C^3\), \(g(0)=0\), and \(Dg(0)=0\). Let \(f\) be \(C^3\), globally strongly convex with globally Lipschitz gradient, and suppose \(\nabla f(0)=(0,\lambda)\) with \(\lambda>0\). In particular \(0\) is the constrained minimizer. Let \(\xi=(\xi_T,\xi_N)\) be bounded and centered, with arbitrary dependence between the two components. At each step use a fresh iid copy, independent of the current state, in
\[
 X'=\Pi_K\bigl(X-\eta(\nabla f(X)+\xi)\bigr).
\]
For all sufficiently small \(\eta>0\) the chain has a unique invariant probability. Expectations below are in that law, with fresh noise when relevant.

Set \(A=D^2_{uu}f(0)\), \(B=D^2_{uv}f(0)\) as a column, \(H=D^2g(0)\), \(L=A+\lambda H\), \(\Sigma=\mathbb E[\xi_T\xi_T^{\mathsf T}]\), and \(c=\mathbb E[\xi_T\xi_N]\) as a column. Let \(S\) solve \(LS+SL=\Sigma\); \(L\) is symmetric positive definite since \(A>0\) and \(H\ge0\). Let \(W\) have the stationary law of the scalar recursion \(W'=[W-\lambda-\xi_N]_+\), and write \(v_0=\mathbb EW+\tfrac12\operatorname{tr}(HS)\). For the normal excess use \(w=(v-g(u))/\eta\) in the local chart; globally write \(w=[v-\widetilde g(u)]_+/\eta\) for any smooth cutoff extension \(\widetilde g\) equal to \(g\) near zero. As \(\eta\downarrow0\),
\[
 (u/\sqrt{\eta},w)\ \longrightarrow\ (G,W),\qquad G\sim N(0,S),\qquad G\ \text{independent of }W,
 \tag{1}
\]
in law with convergence of all fixed moments. In particular \(v/\eta\) converges jointly to \(W+\tfrac12G^{\mathsf T}HG\), not in general independently of \(G\). The constant-step stationary fluctuation satisfies \(\mathbb E\|X\|^2=\eta\,\operatorname{tr}S+o(\eta)\). The mean bias satisfies
\[
 \lim_{\eta\downarrow0}\frac{\mathbb E v}{\eta}=v_0,\qquad
 \lim_{\eta\downarrow0}\frac{\mathbb E u}{\eta}
 =-L^{-1}\left[Bv_0+\tfrac12(D^3_{uuu}f(0):S)
                  +HSB-Hc+\tfrac{\lambda}{2}(D^3g(0):S)\right].
 \tag{2}
\]
For a third derivative tensor \(Q\), the column \(Q:S\) has entry \(\sum_{j,k}Q_{ijk}S_{jk}\). Also \((\mathbb E f(X)-f(0))/\eta\to\lambda\mathbb EW+\tfrac14\operatorname{tr}\Sigma\), by Taylor expansion and the Lyapunov equation.

In particular, take the parabolic epigraph \(g(u)=h u^2/2\) in two dimensions and \(f(u,v)=\lambda v+(a u^2+b v^2)/2\) with \(a,b,h,\lambda>0\). The stationary tangent mean divided by \(\eta\) tends to \(h\,\mathbb E[\xi_T\xi_N]/(a+\lambda h)\). Taking \(\xi_T=\xi_N\) equal to \(\pm c_0\) with probabilities \(1/2\), \(c_0>\lambda\), gives a strictly positive tangent bias and a nonconstant normal-excess law. This tangent bias comes entirely from curvature and contemporaneous cross-covariance; (1) alone does not exhibit it.

## 2. Bounds, localization and the normal recursion

Write \(m,M>0\) for a strong-convexity constant and a gradient Lipschitz constant. The same-noise update is \(q\)-Lipschitz with \(q=(1-2m\eta+M^2\eta^2)^{1/2}\le1-c_1\eta\) for small \(\eta\). The noiseless update sends zero to zero: \(K\) is contained in \(v\ge0\) by its tangent supporting hyperplane. Consequently the pullback iteration from zero with past iid noises converges, since adding one farther step changes the result by at most \(\eta\|\xi\|_\infty q^j\). Its stationary limit has support in the ball of radius \(\eta\|\xi\|_\infty/(1-q)=O(1)\). Coupling any two stationary laws with the same future noises and using \(q^j\|X_0-\widetilde X_0\|\to0\) almost surely gives uniqueness, without any prior moment hypothesis. On this bounded support, \(|X'-X|\le C\eta\) by projection nonexpansiveness and \(\Pi_KX=X\).

Comparison with the projected point \(-\eta\nabla f(0)\) and centering give
\(\mathbb E\|X'\|^2\le q^2\mathbb E\|X\|^2+\eta^2\mathbb E\|\xi\|^2\), hence \(\mathbb E\|X\|=O(\sqrt\eta)\). For the norm of the pullback state one past noise at distance \(j\) has bounded-difference constant \(2\eta\|\xi\|_\infty q^j\). Their squared sum is \(O(\eta)\), so the bounded-differences inequality, applied first to finite pullbacks and then passed to the limit, yields a uniform subgaussian tail for \(\|X\|/\sqrt\eta\) beyond a fixed constant. In particular \(\mathbb E\|X\|^k=O(\eta^{k/2})\) for fixed \(k\), and leaving any fixed neighborhood of zero has probability \(O(e^{-c_2/\eta})\) with \(c_2>0\) depending on the neighborhood.

Fix a sufficiently small chart ball for the current state, so by the deterministic step bound the next state lies in the chart also. For \(\Delta u=u'-u\), \(\Delta v=v'-v\), \(\Delta g=g(u')-g(u)\), the smooth local normal cone gives a multiplier \(R\ge0\) with \(Rw'=0\) and
\[
 \Delta u=-\eta(\partial_u f(X)+\xi_T+R Dg(u')),\quad
 \Delta v=-\eta(\partial_v f(X)+\xi_N-R).
 \tag{3}
\]
Here and below \(Dg\) denotes the gradient column. The projection displacement is at most the length of the unprojected step (compare to the feasible point \(X\)), so \(R\le C\). Define \(R=0\) off the chart event. On that event's complement all rescaled displayed variables are bounded by a fixed power of \(1/\eta\); extending \(g\) as above makes their polynomially bounded contributions to expectations smaller than any power of \(\eta\). On the chart, (3) and complementarity give
\[
 w'=[w-\partial_v f(X)-\xi_N-\Delta g/\eta]_+,\qquad
 R-w'=\partial_v f(X)+\xi_N+\Delta g/\eta-w.
 \tag{4}
\]
The step bound implies \(|\Delta g/\eta|\le C(\|u\|+\eta)\). We choose the chart radius so small that the bounded increment \(d=-\partial_v f(X)-\xi_N-\Delta g/\eta\) in (4) has \(\mathbb E[d\mid X]\le-\lambda/2\) there. The dependence of \(\Delta g\) on the current noise does not affect this assertion, since its absolute bound is deterministic conditional on \(X\).

For an integer \(k\ge2\) and bounded \(d\), Taylor expansion for large \(w\), and a constant bound for small \(w\), give
\([w+d]_+^k-w^k\le k w^{k-1}d+C_k(1+w^{k-2})\).
Use stationarity, the conditional drift on the chart, and the exponentially small exceptional expectation to deduce
\(\mathbb E w^{k-1}\le C_k'(1+\mathbb E w^{k-2})+o(1)\). Induction gives uniform moments of every fixed order for \(w\). The same holds for \(v/\eta\) since \(g(u)=O(\|u\|^2)\) locally. All subsequent uses of (3)–(4) in expectations have the negligible chart error just justified.

## 3. Fast–slow stationary law

Set \(Y=u/\sqrt\eta\). Take a subsequential joint weak limit of \((Y,w)\) using the moment bounds. The fresh noise remains independent of this pair. Since \(\Delta Y=O(\sqrt\eta)\), \(\partial_v f(X)\to\lambda\), and \(\Delta g/\eta\to0\) in probability, one-step stationarity and (4) imply that the joint law is unchanged by \((Y,w)\mapsto(Y,[w-\lambda-\xi_N]_+)\). Testing bounded continuous functions of \(Y\) and a countable determining family of \(w\)-tests, then disintegrating, shows that the conditional \(w\)-law given almost every \(Y\) is invariant for scalar Lindley. This law is unique: pullback from zero gives the supremum of backward partial sums of \(-\lambda-\xi_N\), finite by its strictly negative mean, and every finite initial workload couples to the zero-start workload once the forward sum drops below minus that initial workload. Thus every subsequential joint limit factors. By (4) we also have joint convergence of \(R\) to \(R_0=[\lambda+\xi_N-W]_+\) on each such subsequence. Because \(W'=W-\lambda-\xi_N+R_0\) and the moments are finite, \(\mathbb E R_0=\lambda\).

Taylor expansion in (3), using \(\|v\|_{L^k}=O(\eta)\), \(\|u\|_{L^k}=O(\sqrt\eta)\), yields
\(\Delta Y=-\sqrt\eta\,\xi_T-\eta(A+RH)Y+o_{L^1}(\eta)\) and \(\Delta Y/\sqrt\eta\to-\xi_T\) in \(L^2\). Expand \(e^{i\theta^{\mathsf T}(Y+\Delta Y)}\) to second order in \(\Delta Y=O(\sqrt\eta)\). The expectation of the first-order \(\xi_T\) term is zero by freshness. Divide the stationary identity by \(\eta\). Joint convergence with \(R\), uniform integrability, and \(\mathbb E[R_0\mid G]=\lambda\) in the subsequential limit yield, for its tangent characteristic function \(\phi\),
\[
 (L\theta)\cdot\nabla\phi(\theta)=-\tfrac12\theta^{\mathsf T}\Sigma\theta\,\phi(\theta).
\]
Along \(e^{-Lt}\theta\) this scalar linear ODE and \(\phi(0)=1\) give \(\phi(\theta)=\exp(-\tfrac12\theta^{\mathsf T}S\theta)\), where \(S=\int_0^\infty e^{-Lt}\Sigma e^{-Lt}dt\). Thus every subsequence has the same limit, including when \(\Sigma\) is singular. Uniform higher moments give joint moment convergence, also with bounded \(R\) and the fresh \(\xi\). The limit for \(v/\eta\) follows by Taylor expansion of \(g\), and gives the first part of (2).

## 4. Mean equation: elimination of the unknown fast–slow correlation

Stationarity of \(u\) in (3) gives
\(0=\mathbb E[\partial_u f(X)]+\mathbb E[R Dg(u')]+o(\eta)\). Taylor expansion and (1) give
\[
 \mathbb E[\partial_u f(X)]
   =A\mathbb Eu+B\mathbb Ev+\tfrac{\eta}{2}(D^3_{uuu}f(0):S)+o(\eta).
 \tag{5}
\]
For the projection term one cannot just replace \(R\) by its limit mean; the order-\(\eta\) correlation matters. Product stationarity yields \(\mathbb E[u(w'-w)]=-\mathbb E[w'\Delta u]\) with the globally defined \(w\). Substituting (4) into \(R u'=Ru+R\Delta u\) thereby gives
\[
 \mathbb E[R u']
 =\mathbb E[u\,\partial_v f(X)]
   +\mathbb E[u\,\Delta g/\eta]
   +\mathbb E[(R-w')\Delta u]+o(\eta).
 \tag{6}
\]
The term \(\mathbb E[u\,\xi_N]\) is zero by freshness. The first term in (6) is \(\lambda\mathbb Eu+\eta SB+o(\eta)\). In the second, \(\Delta g/\eta=Dg(u)^{\mathsf T}(\Delta u/\eta)+O(\eta)\) locally. The leading term \(-uDg(u)^{\mathsf T}\xi_T\) has zero mean (use the cutoff extension), while by (3) the absolute expectation of the remaining terms is at most \(C\mathbb E[\|u\|^2(\|u\|+|v|+\eta)+\eta\|u\|]=o(\eta)\). Finally \(\Delta u/\eta\to-\xi_T\) in \(L^2\), and (4) implies
\[
 \eta^{-1}\mathbb E[(R-w')\Delta u]\longrightarrow
 -\mathbb E[(\lambda+\xi_N-W)\xi_T]=-c.
\]
Indeed the term involving \(W\) is independent of the fresh noise (already \(\mathbb E[w\xi_T]=0\) before passage to the limit). Consequently \(\mathbb E[R u']=\lambda\mathbb Eu+\eta(SB-c)+o(\eta)\). Further \(\eta^{-1}\mathbb E[R u'u'^{\mathsf T}]\to\lambda S\) by (1), the joint limit of \(R\), and \(\Delta u=O(\eta)\). Taylor expansion of \(Dg(u')\) now gives
\[
 \mathbb E[R Dg(u')]=\lambda H\mathbb Eu+
   \eta\bigl[HSB-Hc+\tfrac{\lambda}{2}(D^3g(0):S)\bigr]+o(\eta).
\]
All \(C^3\) Taylor remainders divided by \(\eta\) in these expectations tend to zero by the uniform higher-moment bounds and localization. Combine this with (5) and invert \(L\) to obtain (2).

## 5. Prior scope

[Pflug, 1986, SIAM J. Control Optim. 24, 655–666](https://doi.org/10.1137/0324039) already proves normalized invariant-law limits for constrained projected constant-gain stochastic approximation. More precisely, [Pflug's contemporary conference abstract, reproduced on slide/PDF page 7 of Römisch's 2019 lecture](https://www2.mathematik.hu-berlin.de/~romisch/papers/GeorgEm19.pdf#page=7), explicitly announces the degenerate Gaussian limit on the \(\eta^{1/2}\) scale at a noncritical optimizer with boundary curvature at most quadratic, and a typically non-Gaussian \(\eta\)-scale normal limit at a flat boundary. We do not claim priority for the scaling or invariant law in (1); these advance notices do not give the covariance, the curved normal-excess joint law, or an order-\(\eta\) tangent mean, and the full journal theorem was not accessible for exact comparison. The contribution isolated here is the explicit order-\(\eta\) mean (2), including its curvature–cross-covariance term and the product-stationarity calculation (6). [Buche–Kushner, 2002](https://doi.org/10.1137/S0363012999361639) study boundary rate-of-convergence limits for constrained stochastic approximation. [Dieuleveut–Durmus–Bach](https://arxiv.org/abs/1707.06386) analyze the corresponding bias expansion in the unconstrained setup. A recent [boundary-aware extrapolation proposal](https://lacuna.tiptreesystems.com/hypothesis/boundary-aware-richardson-extrapolation-for-projected-stochastic-gradient-09e52157c741c0a1) describes the strictly active scalar Lindley scale heuristically and proposes a mean expansion; it is not a proof of (2). A targeted search did not locate the explicit boundary bias coefficient, but the priority statement is limited by the inaccessible full Pflug paper.