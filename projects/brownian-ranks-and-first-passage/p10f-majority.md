# Requiring more than half the particles to stay positive in count

Use the [origin exponent](p10c-rank-persistence.md) $\beta_n(N)$, and put $a_N=2n/N-1$. Write $\mu$ for standard Gaussian measure and $g(x)=2\mathbf1_{\{x>0\}}-1$. For $0\le a\le1$ let
$$
 J(a)=\inf\left\{\tfrac12\int |f'|^2\,d\mu:\ \int f^2\,d\mu=1,\quad
                       \int g f^2\,d\mu\ge a\right\},
$$
using Gaussian Sobolev functions. The condition in the title concerns the count at each instant. The particles making up the majority can change over time.

**Proposed theorem.** When $\sqrt N\,a_N\to+\infty$,
$$
                 \beta_n(N)\sim N J(a_N).
$$
Here $J(1)=1/2$ and $J(a)\sim a^2/(8\log 2)$ as $a\downarrow0$. This gives the leading constant even between the central window and the fixed-fraction regime.

## 1. Slicing and the fixed-fraction limit

Let $F$ be the unit ground state of the killed Gaussian process in [§1](p10c-rank-persistence.md#1-a-dimension-free-transfer), extended by zero. Under $F^2 d\mu^{\otimes N}$ let $f_i^2$ be the marginal densities relative to $\mu$. Taking the derivative of a Hilbert-space norm bounds $\int |f_i'|^2$ by $\int|\partial_i F|^2$. The same norm inequality for $f=(N^{-1}\sum_i f_i^2)^{1/2}$ bounds its gradient energy by the average of those of the marginals. Since $\int gf^2\ge a_N$ by the support restriction, we get $\beta_n(N)\ge N J(a_N)$.

The same argument for mixtures gives convexity of $J$. It is increasing in the weak sense, with $J(0)=0$ and $J(1)=1/2$ by the Dirichlet half-line problem. It is continuous including at one, by compactness of bounded Gaussian Sobolev balls in $L^2(\mu)$ (truncate the Hermite expansion) and weak lower semicontinuity of the energy. The spectral gap gives $J(a)>0$ for $a>0$, since vanishing energy forces convergence of nonnegative normalized inputs to one.

Suppose $a_N\to a\in(0,1)$. Choose a smooth compactly supported unit $f$ with $\int gf^2>a$ and energy arbitrarily close to $J(a)$ by continuity, approximation and normalization. Take a smooth $h\le g$ with bounded derivative, values in $[-1,1]$ and $\int h f^2>a$. Multiply $\prod_i f(x_i)$ by a smooth cutoff of $N^{-1}\sum_i h(x_i)$ vanishing below a level strictly between $a$ and $\int h f^2$, and equal to one above a slightly higher such level. This gives an interior Dirichlet test for large $N$. Its squared norm tends to one by the law of large numbers. The gradient hitting the cutoff has norm $O(N^{-1/2})$ and the remaining gradient has squared norm at most $N\int |f'|^2$. This proves the matching upper bound by the Rayleigh quotient. At $a=1$ use monotonicity and $\beta_N(N)=N/2$.

## 2. Small bias

For the one-dimensional Ornstein–Uhlenbeck semigroup $P_s$ of speed one, define
$$
 U=\int_0^\infty P_s g\,ds,\qquad
 I=\langle U,g\rangle=\int_0^\infty R(s)\,ds=2\log 2.
$$
The integral converges in $L^2$ by the gap. The covariance formula in [§2](p10c-rank-persistence.md#2-finite-intervals) and $\int_0^1\arcsin(v)\,dv/v=(\pi/2)\log 2$ give the last equality. The integral identity follows by $v=\sin t$, integration by parts and the double-angle formula for the log-sine integral. By Hermite expansion $\tfrac12\int U' f'\,d\mu=\langle g,f\rangle$, and the energy of $U$ is $I$.

Use normalized $1+sU$ at $s\sim a/(2I)$ chosen to give mean sign $a$ (the derivative at zero is $2I$). This gives $J(a)\le(1+o(1))a^2/(4I)$. Conversely for a nonnegative near-minimizer of energy $E=O(a^2)$ put $f=b+v$ with $v$ centered. The gap implies $\int v^2\,d\mu\le2E$. Hence
$$
             a\le 2b\langle g,v\rangle+\int g v^2\,d\mu
                \le2\sqrt{I E}+2E .
$$
This proves the claimed equivalent.

## 3. Moderate deviations

Suppose $a_N\to0$, $\sqrt N a_N\to\infty$. Fix $T,A>0$. On a single stationary path, extended to negative times, use
$$
 Y=\int_{-A}^{T+A}g(X_s)\,ds,\qquad
 I_A=\int_0^A R(s)\,ds.
$$
Tilt by density $1+\epsilon_N Y$ with $\epsilon_N=(1+\eta)a_N/(2 I_A)$ for fixed $\eta>0$. This is a probability density eventually between $1/2$ and two. The mean sign at every $s\in[0,T]$ is at least $(1+\eta)a_N$ by the covariance identity. Under $N$ independent tilted laws the centered empirical sign average is uniformly $O_{\Pr}(1/\sqrt N)$ on $[0,T]$. Indeed the same brackets as in §2 of the main proof have $L^2$ widths at most $\sqrt2$ times the original bounds, so the bracketing maximal inequality for bounded functions applies uniformly. Alternatively, obtain the tilted paths by independently accepting stationary paths with probability $(1+\epsilon_N Y)/2$. The class of signs times these acceptance indicators has the same time brackets and a uniformly bounded entropy integral. Tightness follows by the same bracketing theorem even allowing the tilt parameter to vary, since a mesh of width $\delta$ in that parameter changes the indicator on a set of probability $O_{A,T}(\delta)$. The number of trials to get $N$ paths is $2N+O_{\Pr}(\sqrt N)$ and discarding or supplying the excess costs $O_{\Pr}(\sqrt N)$ in the sum.

Thus survival has tilted probability tending to one. The relative entropy of the product tilt is
$$
 (1+o(1))N\epsilon_N^2\mathbf E Y^2/2
        \le (1+o(1))N\epsilon_N^2 (T+2A) I
$$
by Taylor expansion and covariance integration. Relative entropy decreases on passing to the binary survival indicator. If its tilted probability is $p$, the entropy is at least $p\log(1/Q_N(T))-\log 2$. By (1) of the main proof, $\beta_n(N)T\le-\log Q_N(T)$. Therefore
$$
 \limsup_N\frac{\beta_n(N)}{Na_N^2}
       \le \frac{(1+\eta)^2(T+2A)I}{4T I_A^2}.
$$
Take $T\to\infty$, then $A\to\infty$ and $\eta\downarrow0$. This matches the lower bound. Subsequences now give the full assertion. $\square$
