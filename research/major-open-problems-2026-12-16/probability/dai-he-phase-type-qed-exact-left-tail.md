# The stationary QED left tail: an exact phase-type formula and failure of service insensitivity

Research draft, 18 December 2026. Independently checked by a second internal reader; not externally refereed.

## 1. Exact source, model, and result

Dai–He, [*Many-server queues with customer abandonment: numerical analysis of their diffusion model*](https://cde.nus.edu.sg/isem/wp-content/uploads/sites/12/2019/04/SSY13.pdf#page=21), *Stochastic Systems* 3 (2013), 96–146, §3.2.2, printed p. 116, say the left tail of \(e^\mathsf{T}\check X(\infty)\) in their phase-type QED diffusion (2.26) is unknown for \(d>1\), and report numerical evidence of insensitivity to the service law beyond its mean. We compute its logarithmic Gaussian tail coefficient for every phase-type law without abandonment and for the positive-abandonment regime specified below. A pair of hyperexponential laws with equal **first two** moments refutes the numerical insensitivity extrapolation at the level of this coefficient.

Use a proper phase-type service law: \(p\) is the column vector of initial phase probabilities, \(q_{ij}\ge0\) is the rate of a transient phase change \(i\to j\) for \(i\ne j\), and \(d_i\ge0\) is the absorption rate from phase \(i\). Write \(e=(1,\ldots,1)^\mathsf{T}\), \(Q=(q_{ij})\) off diagonal with \(q_{ii}=-(d_i+\sum_{j\ne i}q_{ij})\), \(R=-Q^\mathsf{T}\), and
\[
 S(t)=e^\mathsf{T}e^{-Rt}p,\qquad
 \mu=\bigg(\int_0^\infty S(t)\,dt\bigg)^{-1},\qquad
 \gamma=\mu R^{-1}p .
\]
Remove the phases not reachable from the support of \(p\), so \(\gamma_i>0\). Removed coordinates of (2.26) form a deterministic autonomous stable linear subsystem and are zero in stationarity. Here \(R\) is a nonsingular \(M\)-matrix and \(e^\mathsf{T}R=(d_i)_i\ge0\). Let \(a=c_a^2\ge0\) be the finite squared coefficient of variation of the renewal interarrivals, \(\beta\) the QED staffing parameter, and \(\alpha\ge0\) the patience density at zero. The source diffusion is
\[
 dX_t=\big[-\beta\mu p - R X_t+(R-\alpha I)p (e^\mathsf{T}X_t)^+\big]\,dt+\sigma\,dW_t, \qquad \sigma\sigma^\mathsf{T}=\Sigma .
\]
Its covariance \(\Sigma\) is (2.24) of Dai–He with \(\rho=1\), equivalently (2) below. We assume either \(\alpha>0\) and arbitrary \(\beta\), or \(\alpha=0\) and \(\beta>0\). By [Dieker–Gao, *Positive recurrence of piecewise Ornstein–Uhlenbeck processes and common quadratic Lyapunov functions*](https://doi.org/10.1214/12-AAP870), Theorems 2–3, there is a unique stationary law: their nonsingular \(M\)-matrix and column-sum assumptions were just checked, and \(\Sigma\) is positive definite as shown below.

**Theorem.** If \(0\le\alpha\le\inf_{t\ge0}[-S'(t)/S(t)]\), then, writing \(N_\infty=e^\mathsf{T}X_\infty\),
\[
 \boxed{\displaystyle
  \lim_{z\to\infty} z^{-2}\log \mathbb P(N_\infty<-z)
  =-\frac{1}{2v},
  \qquad v=1+\mu(a-1)\int_0^\infty S(t)^2\,dt .}
 \tag{1}
\]
Here \(S(t)>0\) at every finite \(t\). The condition includes every phase-type law at \(\alpha=0\), and every mixture of positive exponential rates when \(\alpha\) does not exceed the smallest component rate. The lower bound in (1), alone, holds without the hazard condition. The theorem is about the stationary **diffusion (2.26)**. It does not assert a simultaneous queue-size and tail limit, any new stationary interchange theorem, or a left exponent formula above the hazard condition.

## 2. The comparison Gaussian and its time covariance

For \(u_i\) the \(i\)-th coordinate vector, the source covariance is the arrival-mark contribution plus the service-transition contribution:
\[
 \Sigma=\mu\big(\operatorname{diag}(p)+(a-1)pp^\mathsf T\big)
 +\sum_i\gamma_i d_i u_i u_i^\mathsf T
 +\sum_{i\ne j}\gamma_i q_{ij}(u_j-u_i)(u_j-u_i)^\mathsf T .
 \tag{2}
\]
For clarity, the arrival contribution is the sum of \(\mu a\,pp^\mathsf{T}\) from the arrival count and \(\mu(\operatorname{diag}(p)-pp^\mathsf{T})\) from its phase marks. At a service-phase completion from \(i\), the mark is \(u_j-u_i\) or \(-u_i\) on absorption. Its uncentered second moment equals its covariance plus its mean outer product: these are exactly the \(H^i\) and completion-count terms in (2.24), with rate \(\gamma_i(d_i+\sum_{j\ne i}q_{ij})\). The arrival term is positive semidefinite even at \(a=0\). The service contribution is positive definite: a vector annihilated by its quadratic form agrees across every retained positive-rate phase transition and vanishes at each positive-rate exit. Every retained phase has a positive-rate path to absorption, so the vector must vanish.

Set \(D=\operatorname{diag}(\gamma)\). When \(a=1\), (2) equals \(RD+DR^\mathsf{T}\): the off-diagonal entries agree directly, and the diagonal entries agree by \(R\gamma=\mu p\). Hence the covariance of the unperturbed linear OU is
\[
 C=\int_0^\infty e^{-Rt}\Sigma e^{-R^\mathsf{T}t}\,dt
 =D+\mu(a-1)\int_0^\infty e^{-Rt}pp^\mathsf{T}e^{-R^\mathsf{T}t}\,dt .
\]
In particular \(v=e^\mathsf{T}Ce\) is as in (1), since \(e^\mathsf{T}\gamma=1\). Crucially, the projected time covariance
\[
 k(t)=e^\mathsf{T}C e^{-R^\mathsf{T}t}e
 =\mu\int_0^\infty S(t+s)\,[1+(a-1)S(s)]\,ds
 \tag{3}
\]
is strictly positive for every \(t\ge0\). For the \(D\) part use \(e^\mathsf{T}D=\gamma^\mathsf{T}\) and \(\gamma=\mu\int_0^\infty e^{-Rs}p\,ds\). For the other part multiply the two factors of \(p\) in the integral. The bracket is nonnegative even at \(a=0\), and strictly positive where \(S(s)<1\), which holds on a set of positive measure. In particular \(v>0\).

## 3. Upper bound from the sign of the feedback kernel

Put \(N_t=e^\mathsf{T}X_t\) and start the stationary diffusion at time 0, independently of its future Brownian motion. Variation of constants at time \(T\) gives
\[
 \begin{split}
 N_T={}&e^\mathsf{T}e^{-RT}X_0-\beta\mu\int_0^T S(u)\,du
       +e^\mathsf{T}\int_0^T e^{-R(T-s)}\sigma\,dW_s\\
 &+\int_0^T [-S'(u)-\alpha S(u)]\,N_{T-u}^{+}\,du .
 \end{split}
\]
The last term is nonnegative under the hazard condition. The other terms converge in law as \(T\to\infty\) to a Gaussian of mean \(-\beta\) and variance \(v\): \(R\) is exponentially stable, so the initial term goes to zero in probability without a moment assumption, and the stochastic integral has covariance tending to \(C\). By stationarity, \(N_\infty\) is stochastically no smaller than this Gaussian (apply the comparison to bounded continuous increasing tests and pass to the limit). Therefore \(\limsup z^{-2}\log\mathbb P(N_\infty<-z)\le-1/(2v)\).

## 4. Lower bound by a most likely underloaded path

Ignore the bounded constant term in the drift on the \(z\)-scale. For the remaining positively homogeneous nonlinear drift, construct a deterministic controlled path from 0 ending with its total below \(-1\). On the negative half-space, its drift is simply \(-Rx\). For \(s\le0\) define
\[
 x_\star(s)=-v^{-1} C e^{R^\mathsf{T}s}e,\qquad
 u_\star(s)=-v^{-1}\sigma^\mathsf{T} e^{R^\mathsf{T}s}e.
\]
Since \(RC+CR^\mathsf{T}=\Sigma\), this path satisfies \(\dot x_\star=-Rx_\star+\sigma u_\star\). Its projection is \(-k(-s)/v<0\) by (3), exactly the side where the nonlinear feedback vanishes. Its total is \(-1\) at 0; moreover
\(\frac12\int_{-\infty}^0|u_\star(s)|^2\,ds=1/(2v)\), by the defining integral for \(C\).

For fixed \(\eta>0\) and \(T>0\), first join 0 to \((1+\eta)x_\star(-T)\) along a straight segment in one time unit and then follow \((1+\eta)x_\star\) from \(-T\) to 0. The joining segment stays in the nonpositive half-space. With the invertible square root \(\sigma=\Sigma^{1/2}\) choose its control \(\sigma^{-1}(\dot x+Rx)\). Its energy is \(O_\eta(\|x_\star(-T)\|^2)=o(1)\) as \(T\to\infty\), while the following segment costs at most \((1+\eta)^2/(2v)\). The final total is \(-1-\eta\).

To get a stationary lower bound, restrict \(X_0\) to a fixed ball of positive stationary mass. Conditional on any such starting point, \(X/z\) has initial value uniformly tending to zero and a constant drift term \(-\beta\mu p/z\). The solution map of the additive integral equation with globally Lipschitz homogeneous drift is uniformly continuous on a fixed time horizon in the initial point, the constant drift, and the supremum norm of the driving path, by Grönwall. Thus for \(z\) large, \(W/z\) sufficiently close to the deterministic integral \(H\) of the chosen control \(u\) forces \(e^\mathsf{T}X_{T+1}<-z\). The desired driving-path probability has \(\liminf z^{-2}\log\) at least \(-\frac12\int|u|^2\). For example, by Cameron–Martin translation, restrict the unshifted Brownian path to an event of fixed positive probability on which its supremum and \(|\int u\,dW|\) are both at most some fixed \(M\); the shift by \(zH\) costs at most the factor \(\exp(\tfrac12z^2\int|u|^2+zM)\) on that event. The fixed stationary ball cost contributes no \(z^2\) term. Stationarity, \(T\to\infty\), then \(\eta\downarrow0\) give the lower bound in (1). The sign of the feedback kernel outside the negative half-space was not used here.

## 5. An exact two-moment counterexample and literature boundary

Fix mean-one Erlang-2 interarrivals, so \(a=1/2\), and exponential patience of rate \(\alpha=1/2\). Consider service mixtures of exponentials parameterized by their random component mean \(M\):
\[
 \begin{array}{c|c|c}
    & M \text{ values} & \text{probabilities in that order} \\ \hline
 A & 2/3,\ 4/3 & 1/2,\ 1/2\\
 B & 1/2,\ 11/9 & 4/13,\ 9/13 .
 \end{array}
\]
Both have \(\mathbb E M=1\), \(\operatorname{Var}M=1/9\), hence equal service mean 1 and second moment \(20/9\); the smallest component rate in both is greater than \(1/2\). In a two-point mixture with support \(x,y>0\), integrate \(S(t)^2\) using an independent copy \(M'\):
\[
  \int_0^\infty S(t)^2\,dt
   =\mathbb E\frac{MM'}{M+M'}
   =\tfrac12\mathbb E M-\frac{\operatorname{Var} M}{2(x+y)} .
\]
Therefore this integral is \(17/36\) for \(A\) and \(29/62\) for \(B\). The two left-tail coefficients are respectively \(-36/55\) and \(-62/95\). For Poisson arrivals \(a=1\), the formula instead gives the service-insensitive coefficient \(-1/2\) throughout the stated hazard range.

[Goldberg, *On the steady-state probability of delay and large negative deviations for the \(GI/GI/n\) queue in the Halfin–Whitt regime*](https://arxiv.org/abs/1307.0241), Theorem 3, proves Gaussian-order bounds in the no-abandonment queue, not the exact phase-type coefficient here. [Mukherjee–Li–Goldberg, *Large deviations analysis for the \(M/H_2/n+M\) queue in the Halfin–Whitt regime*](https://arxiv.org/abs/1803.01082), Theorem 1, disproves Dai–He's distinct, numbered **right**-tail conjecture in the Poisson/hyperexponential setting. We do not claim that prior answer or new limit interchange. The Gaussian covariance (3) is the familiar infinite-server covariance, not a new infinite-server formula; the transfer to a sharp left coefficient uses the nonnegative feedback kernel and a matching controlled path confined to the underloaded side. Searches using the exact Dai–He left-tail passage, negative-deviation terminology, and the phase-type hazard and infinite-server formulations turned up no exact coefficient for the stated phase-type diffusion regime.
