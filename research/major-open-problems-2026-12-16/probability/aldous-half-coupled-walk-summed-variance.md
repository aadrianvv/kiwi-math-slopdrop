# The summed variance for Aldous's half-coupled walks

Start the two walkers at the same site, taken to be zero. Use the edge-coupled walks of [Aldous, “An unusually-coupled simple random walk”](https://www.stat.berkeley.edu/~aldous/Research/OP/half_coupled.html), for which either marginal has jump rate \(1/2\) to each neighbor. Write \(p_t(i)\) for that marginal's heat kernel. Then the positive excess coincidence probability in the question satisfies
\[
 v(t):=\sum_{i\in\mathbb Z}
 \bigl[\Pr(X_1(t)=X_2(t)=i)-p_t(i)^2\bigr]
 \ \sim\ \frac{1}{4\sqrt\pi}\,t^{-3/2}.
 \tag{1}
\]
This directly gives the order requested on the linked page and its leading constant. Unlike the [fixed-site fluctuation theorem](aldous-lanoue-averaging-fixed-site-fluctuations.md), this is a sum over all sites. The June 2021 update links [Quattropani–Sau](https://arxiv.org/abs/2106.09552), who study the binomial-splitting dual and Nash/mixing estimates on sequences of finite graphs (including the two-particle comparison, §5.2). That is closely related, but the finite-graph mixing statement does not give (1). Focused searches did not find an exact infinite-line leading constant.

## Exact identities

Use unit rate clocks on edges and start the averaging mass at \(\delta_0\), with process denoted here by \(x_t(i)\) to avoid confusion with the two walker positions. Conditional on the edge clocks, run two independent walker choices, letting a walker at either end of the ringing edge choose between its two endpoints with probabilities \(1/2,1/2\). Each conditional single-walker mass is \(x_t\), since such an update makes its two endpoint probabilities equal to their average. Unconditionally this pair has exactly the rates on Aldous's page: when the walkers are adjacent, their common edge gives each of the two coalescences and the swap at rate \(1/4\); their two external edges give the independent outward jumps at rate \(1/2\). At a shared site each of its two edges gives the three listed nontrivial moves at rate \(1/4\), and outside adjacency only independent jumps remain. Consequently the difference in the summand in (1) is \(\operatorname{Var}(x_t(i))\), with mean \(p_t(i)\), not variance around a spatially constant law.

Write \(b_u(a)=p_u(a+1)-p_u(a)\), \(B_0(u)=\sum_a b_u(a)^2\), \(D_u(a)=\partial_u p_u(a)\), and \(k_0(u)=\sum_a D_u(a)^2\). Let \(Q_0(u)=\sum_a E[(x_u(a+1)-x_u(a))^2]\). The mass stochastic convolution in the base proof, or direct compensation of the edge averages against the backward heat kernel, gives by Poisson isometry and summing over \(i\)
\[
 v(t)=\tfrac14(Q_0*B_0)(t).
\tag{2}
\]
The gradient is the conservative transfer process that sends its full mass at a clock to its two neighbors equally. Its squared-mean identity, also by the compensated Poisson isometry, then gives positive scalar renewal \(Q_0=B_0+Q_0*k_0\). Fourier transformation for the rate-one walk yields
\[
 \int_0^\infty B_0=1,\quad \int_0^\infty k_0=\tfrac12,\quad
 k_0(t)=O((1+t)^{-5/2}),\quad
 B_0(t)\sim (4\sqrt\pi)^{-1}t^{-3/2}.
\tag{3}
\]
In detail the heat multiplier is \(e^{-t\lambda(\theta)}\), \(\lambda=1-\cos\theta\). The Fourier expressions for \(B_0,k_0\) have integrands \(2\lambda e^{-2t\lambda}\) and \(\lambda^2 e^{-2t\lambda}\), with \(d\theta/(2\pi)\); the last equivalent follows by \(\theta=y/\sqrt t\). Integrating the renewal equation first on finite time intervals proves \(\int Q_0\le2\), and then integrating on the full line proves equality.

## Pointwise renewal asymptotics

As in the base proof, the bound \(Q_0(t)=O((1+t)^{-3/2})\) follows by splitting its renewal at \(u=\delta t\), \(\delta>0\) small: the shorter ages have weighted-supremum coefficient \((1-\delta)^{-3/2}/2<1\); the longer ages contribute at most \(C_\delta(1+t)^{-5/2}\int Q_0\).

For any fixed \(L\), the convolution \(Q_0*k_0\) on \(u\in[L,t/2]\), divided by \(B_0(t)\), is at most \(C\int_L^\infty k_0\). On \(u\in[t/2,t]\) it is \(O(t^{-1})\) in the same normalization by \(\int Q_0=2\) and the \(k_0\) bound in (3). On \([0,L]\), \(B_0(t-u)/B_0(t)\to1\) uniformly. Taking upper and lower limits in the renewal equation, then \(L\to\infty\), gives
\[
 \limsup_{t\to\infty}\frac{Q_0(t)}{B_0(t)}
 \le1+\tfrac12\limsup_{t\to\infty}\frac{Q_0(t)}{B_0(t)},\qquad
 \liminf_{t\to\infty}\frac{Q_0(t)}{B_0(t)}
 \ge1+\tfrac12\liminf_{t\to\infty}\frac{Q_0(t)}{B_0(t)}.
\]
Both limits are finite, so \(Q_0\sim2B_0\). In (2), the two fixed end windows of the convolution \(Q_0*B_0\), relative to \(B_0(t)\), tend respectively to \(2\int_0^L B_0\) and \(\int_0^L Q_0\). The middle part has upper bound \(C B_0(t)\int_L^\infty(1+u)^{-3/2}du\) by splitting at \(t/2\). Send \(L\to\infty\): \(Q_0*B_0\sim4B_0\), proving (1) directly, without a Tauberian inference.

For an exact check, the Laplace transform for \(s>0\) is \(\widehat v(s)=\widehat B_0(s)^2/[2+s\widehat B_0(s)]\), where \(\widehat B_0(s)=1-\sqrt{s/(s+4)}\). Indeed the Fourier integral of \(1/(s+2-2\cos\theta)\) is \(1/\sqrt{s(s+4)}\), and \(\widehat k_0(s)=1/2-(s/4)\widehat B_0(s)\). This gives the same small-\(s\) transform expansion \(1/2-\sqrt{s}/2+O(s)\).