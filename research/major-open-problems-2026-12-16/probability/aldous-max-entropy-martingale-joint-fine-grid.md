# The joint fine-grid regime for Aldous's entropy martingale

Research draft, 18 December 2026. Companion to [the iterated exact grid limit](aldous-max-entropy-martingale-exact-discrete-limit.md). We use the same discrete Shannon-entropy optimizer and inherited priority, not a different continuum objective.

**Theorem.** For any integer sequence \(N=N(T)\) with
\[
                              N/\sqrt T\longrightarrow\infty,
 \tag{1}
\]
Aldous's entropy-maximizing lattice win martingales converge, after the original space and time rescaling, to \(dX_t=2\cos(\pi X_t/2)\,dB_t/(\pi\sqrt{1-t})\) on the whole closed time interval. Thus (1), the mesh being small relative to a typical diffusive step, suffices for a genuine joint limit. The initial value is \(X_0=0\); the argument is uniform on compact interior sets of starting points. We make no claim at bounded \(N/\sqrt T\).

We work directly with the lattice Bellman operator (2) of the base proof. For a law \(q\) on the scaled grid, its normalized one-step entropy is \(H(q)-\log N\). The normalized remaining value \(u_k^N\) with \(k\) unrestricted steps and a final Bernoulli is the sum of these normalized entropies and the final Bernoulli entropy. Write \(d(x)=1-|x|\).

## 1. A widened supersolution and its local lattice estimate

Fix \(0<\eta<1/4\), set \(a_\eta=\pi/[2(1+\eta)]\), and write
\[
 \varphi_\eta(x)=\log\cos(a_\eta x),\qquad
 r_\eta(x)=a_\eta^{-1}\cos(a_\eta x).
\]
Use \(h_0^\eta=0,\ h_m^\eta=m\varphi_\eta+c_m^\eta\) with \(c_1^\eta=0\) and \(c_{m+1}^\eta-c_m^\eta=\frac12\log(2\pi/(m a_\eta^2))\). These comparison values are finite even at the endpoints of the actual grid. In the following constants for widened domains are uniform for \(0<\eta<1/4\).

For \(m\ge1\) an upper bound for the lattice Bellman operator \(\mathcal T_N h_m^\eta(x)\) is obtained using the convex-dual multiplier \(-m\varphi_\eta'(x)\) at \(x\) and extending the sum to the widened interval \([-1-\eta,1+\eta]\). In this sum the integrand is unimodal, with maximum \(e^{h_m^\eta(x)}\) at \(x\), so the mesh integral differs from the full corresponding integral above by at most \(2e^{h_m^\eta(x)}/N\) (compare the two monotone halves to the adjacent grid intervals). The normalized integral is bounded below by \(c r_\eta(x)/\sqrt m\) times that maximum. The endpoint-uniform Laplace estimate of the base paper, applied after affine rescaling of the widened domain, then gives the **global one-sided** bound
\[
       \mathcal T_N h_m^\eta(x)-h_{m+1}^\eta(x)
        \le C\big(m^{-1/2}+\sqrt m/(N\eta)\big),
 \tag{2}
\]
since \(r_\eta(x)\ge c\eta\) on the actual domain. For \(m=0\) this upper error is at most \(C+|\log\eta|\) by the entropy of the uniform grid. Summing the right sides in (2) up to \(T-1\) is \(o(T)\) for each fixed \(\eta\) under (1). Uniform differences propagate monotonically under the Bellman operator, so this gives \(u_{T-1}^N\le h_{T-1}^\eta+o(T)\) at any state (the bounded \(u_0^N-h_0^\eta\) is immaterial).

The corresponding **two-sided** local estimate holds on any fixed spatial interior compact with \(m\) a positive fraction of \(T\), both for the whole actual grid and for the grid restricted to \(|y-x|\le d(x)/2\). In these cases optimizing the mean-\(x\) entropy with weight \(h_m^\eta\) gives
\[
 h_{m+1}^\eta(x)+o(1),\qquad
 E[m(Y-x)^2]=r_\eta(x)^2+o(1),\qquad
 E[e^{\theta m(Y-x)^2}]\le C
 \tag{3}
\]
for some \(\theta>0\). The same conclusions hold locally if \(\eta\to0\), with a fixed spatial compact. To verify this, use \(w=\sqrt m(y-x)/r_\eta(x)\) and the scaled tilted exponent \(-m\Psi_x(w/\sqrt m)+bw\) of the base proof. The scaled grid step \(\sqrt m/(N r_\eta(x))\) tends to zero uniformly on the compact. Both grids contain every fixed bounded scaled interval for large \(T\), even with the extra truncation. On bounded intervals the tilted Riemann sums with their first two moments converge uniformly for \(|b|\le1\) to the Gaussian tilted integrals, by the Taylor estimate and ordinary Riemann approximation. The tails are uniformly small: the normalized quadratic and linear exponent bounds give a dominating exponential tail when \(m\) is large, and for scaled mesh \(\le1\) its mesh-weighted geometric sum has the same exponential bound. Mean zero in scaled coordinates forces \(b=o(1)\) by monotonicity of the tilted mean. This proves the value and variance statements, and the exponential estimate follows by using half of the global strong-concavity bound to absorb \(\theta m(y-x)^2\), as in the base proof. For fixed \(\eta,\delta\) this proof is uniform on \(d(x)\ge\eta\), \(m\ge\delta T/2\); here \(r_\eta(x)\le C d(x)\), so also \(E[(Y-x)^2]\le C d(x)^2/m\) with an absolute \(C\) for all sufficiently large \(T\).

## 2. A lower value bound without losing \(\log N\) at late times

Fix also \(0<\delta<1/4\). Start at 0 (or a compact interior point). Until the first step landing at \(d(x)<\eta\), or time \(\lfloor(1-\delta)T\rfloor/T\), whichever comes first, use the locally truncated optimizing law in (3), with \(m\) the number of unrestricted steps remaining after the step. This is a martingale rule. At the stopping time its position has \(d(x)\ge\eta/2\), because its increments are bounded by \(d(x_{\rm previous})/2\). In all these steps \(m\ge \delta T/2\) for large \(T\).

The early spatial exit probability is \(O_\delta(\eta)\). Indeed for \(F(x)=(1-x^2)^{-1}\), the Hessian along a segment of length at most \(d(x)/2\) is bounded by \(C F(x)/d(x)^2\). Taylor's formula, the zero mean increment and (3) bound the conditional expected value at the next stopped step by \((1+C/m)F(x)\). The product before the time cutoff is bounded by a constant depending only on \(\delta\). At a spatial exit \(F(x)\ge1/(2\eta)\), which gives the bound, uniformly for compact starting points.

For any position \(x\) at the stopping time, use the following fallback through the remaining \(k\) unrestricted steps. At each step use an independent uniform increment on integer grid steps from \(-j\) to \(j\), where \(j=\lfloor N d(x)/(4\sqrt T)\rfloor\) and \(x\) is the position at that step. The increment law is always symmetric, possibly deterministic, and never reaches an endpoint from an interior state. Crucially its entropy obeys
\[
         \log(2j+1)-\log N\ge -\tfrac12\log T+\log d(x)-\log4,
 \tag{4}
\]
including when \(j=0\). For \(g(x)=\log(1-x^2)\), Taylor's formula with \( |g''|\le C/d(x)^2\) on this relative step range gives a conditional expected decrement at most \(C/T\). Since \(g(x)\) and \(\log d(x)\) differ by at most \(\log 2\), the fallback normalized value through \(k\le T\) steps, including the final Bernoulli, is at least
\[
                       -\tfrac{k}{2}\log T + k\log d(x)-Ck .
\]
At the stopping location \(d(x)\ge\eta/2\); also \(\varphi_\eta(x)\le\log(d(x)+\eta)+C\) and \(c_k^\eta\le-\tfrac{k}{2}\log k+Ck\) for \(k\ge1\). Thus the deficit relative to \(h_k^\eta\) is at most
\[
                              C k+\tfrac k2\log(T/k)
 \tag{5}
\]
(and is nonpositive at \(k=0\)). This uniform bound is the reason not to use a deterministic fallback, whose normalized entropy can lose order \(T\log N\).

During the preferred phase, the local value identity (3) telescopes in expectation up to stopping, with total error \(o(T)\). The remaining deficit (5) is \(O(T)\) on an early spatial exit, and \(O(T\delta\log(e/\delta))\) when stopping at the time cutoff. The competitor therefore proves the lower value estimate
\[
 u_{T-1}^N(0)\ge h_{T-1}^\eta(0)
       -T\big(C_\delta\eta+C\delta\log(e/\delta)+o(1)\big).
 \tag{6}
\]
This holds for each fixed \(\eta,\delta\) under (1). It also holds locally uniformly in the starting state, with the early-exit constant adjusted for the chosen compact.

## 3. Aggregate relative entropy and localization

For the true grid optimizer define its reference kernel at each unrestricted step to be the full-grid entropy optimizer of \(h_m^\eta\) with the same mean, with deterministic endpoint laws when the mean is an endpoint. The finite-space relative-entropy identity (4) of the base proof also holds with the common normalization \(-\log N\); at the actual endpoints it simply gives zero conditional relative entropy. Telescoping along the true optimizer bounds the expected sum of its conditional relative entropies by \(h_{T-1}^\eta(0)-u_{T-1}^N(0)\), plus the sum of the upper errors in (2) and a bounded terminal error. By (2) and (6),
\[
 \limsup \frac1T E\sum_i D_i^\eta
             \le C_\delta\eta+C\delta\log(e/\delta).
 \tag{7}
\]
There is no absolute global error bound assumed for the widened potential near the actual endpoints.

Along any sequence under (1), choose \(\delta_j\downarrow0\), then \(\eta_j\downarrow0\) with \(C_{\delta_j}\eta_j\to0\), and send \(j\) to infinity slowly along the sequence, so that the fixed-parameter estimates above hold with vanishing errors. This selects comparison widths \(\eta_T\downarrow0\) with \(E\sum_i D_i^{\eta_T}=o(T)\). It imposes no extra requirement on the sequence (1).

Stop now on leaving any fixed spatial compact \(|x|<1-\zeta\), and first work on \(t\le1-\gamma\) for fixed \(\zeta,\gamma>0\). Before this stop the reference lattice moments and exponential bound (3) hold uniformly with \(\eta=\eta_T\), and \(r_{\eta_T}\to r\) uniformly there. The conditional entropy comparisons of the base proof imply that the conditional bracket and Lindeberg errors tend to zero on the stopped intervals: divide the one-step error \(C(\sqrt{D_i^{\eta_T}}+D_i^{\eta_T})\) by \(m\ge\gamma T/2\), sum, and use (7) and Cauchy–Schwarz. The tail estimate is identical. The bounded stopped martingales are tight, their jumps vanish, and limits solve the diffusion martingale problem on the open spatial compact. They are supported in its closure because exit overshoots vanish; a bounded martingale started at an extreme point of this interval must stay there. Thus each limit is the unique diffusion (1) stopped on that spatial boundary. Equivalently one can use smooth tests constant near the two stopping endpoints in the bracket argument.

For the original processes, the probability of an exit by \(1-\gamma\) is bounded in the limit above by the probability that the stopped diffusion reaches the same spatial boundary by that time (closed maximum event and stopped-process convergence). Now send \(\zeta\downarrow0\): (1) does not hit the actual endpoints at any time \(<1\), so this probability tends to zero. This removes spatial localization and proves convergence on all compact time intervals before time 1. The terminal Doob estimate in the base proof applies without change: the exact grid martingale terminal square is 1 and the limiting diffusion from the base theorem converges to an endpoint a.s. at time 1. Thus convergence holds on the entire closed interval, also for linear interpolations, proving the theorem.