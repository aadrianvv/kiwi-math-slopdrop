# The limit of Aldous's discrete maximum-entropy win martingales

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

[David Aldous, 2019, *What is the max-entropy win-probability martingale?*](https://www.stat.berkeley.edu/~aldous/Research/OP/max_ent_mg.html) asks to formalize the limit of the actual finite-state maximum-Shannon-entropy martingales in his [three-page discrete model, (1)–(7)](https://www.stat.berkeley.edu/~aldous/Research/OP/ent-MG.pdf), and identify the diffusion and half-time law. The theorem below proves the limit in the iterated fine-space then fine-time regime used in the heuristic, also along sufficiently fine suitable joint sequences. It resolves which boundary behavior that discrete regime selects.

**Theorem.** For integers \(N,T\), take Aldous's grid \(\{-N,\ldots,N\}\), fix the initial state \(0\) and the terminal state to be one of \(\{-N,N\}\), and maximize the joint Shannon entropy of the path among martingales. Let \(X^{N,T}\) be the linearly interpolated path divided by \(N\), on the time interval \([0,1]\). As first \(N\to\infty\) with \(T\) fixed and then \(T\to\infty\), its law on \(C([0,1])\) converges to the continuous martingale \(X\) with \(X_0=0\) and
\[
 dX_t=\frac{2\cos(\pi X_t/2)}{\pi\sqrt{1-t}}\;dB_t,\quad t<1.
 \tag{1}
\]
It does not hit the two endpoints before time 1 and \(X_1\in\{-1,1\}\) almost surely. Equivalently there is a deterministic sequence of thresholds \(N_T\) such that the same limit holds whenever \(N\ge N_T\) as \(T\to\infty\). No assertion for an arbitrary joint growth rate of \(N,T\) is made. The normalized entropy value is evaluated in §5; an explicit Brownian-bridge formula for the half-time density is also given there.

After the affine change to \([0,1]\), (1) is the optimizer already found by [Backhoff-Veraguas–Beiglböck, *The most exciting game*, ECP 2024, Theorem 1.1](https://arxiv.org/html/2305.14037#S1.SS1) for a continuous-time specific-relative-entropy problem. Their §2 relates the two entropy objectives, but does not establish convergence of the optimizers of Aldous's discrete model. [Guo–Possamai–Reisinger, PTRF, (1.3)–(1.10)](https://link.springer.com/article/10.1007/s00440-024-01340-x) study a different continuous objective that stops accumulating entropy when the game terminates early; their absorbing-boundary PDE and its numerical approximations are not the discrete model limit here. [Backhoff–Wang–Zhang](https://arxiv.org/abs/2412.01995) study the multiple-outcome continuous problem. The new argument is convergence of the **discrete Shannon-entropy optimizer** to the first diffusion, not its identification as a continuous entropy optimizer.

## 1. Finite horizon, then fine spatial grid

Set \(a=\pi/2\), and work on the rescaled grid \([-1,1]\cap N^{-1}\mathbb Z\). Write
\[
 u_0(x)=H_2((1+x)/2),
\]
the entropy of the forced last Bernoulli jump (with entropy zero at endpoints). Let \(e^N_k(x)\) be the optimal remaining entropy when \(k\) unrestricted transitions and then that last Bernoulli transition remain. Entropy's chain rule and backward induction give the optimizer as a Markov chain: at each point the admissible next law has its present point as mean, and each subsequent history attains no more than the value at its new point. Taking the entropy-maximizing law recursively attains all these bounds. The final Bernoulli transition is fixed by the martingale constraint, and each interior optimizing transition is unique by strict entropy concavity.

Put \(u^N_k=e^N_k-k\log N\). Introducing the mean multiplier gives
\[
 u^N_{k+1}(x)=\inf_{\lambda\in\mathbb R}
    \log\left(\frac1N\sum_{y\in[-1,1]\cap N^{-1}\mathbb Z}
                    e^{u^N_k(y)+\lambda(y-x)}\right).
 \tag{2}
\]
At an interior grid point the infimum is attained by the multiplier making the tilted mean equal \(x\); the corresponding tilt, normalized to mass one, is the transition. At an endpoint the only transition is deterministic, so \(u_k^N(\pm1)=-k\log N\).

For each fixed \(k\), \(u_k^N(x)\) converges uniformly at grid points in compact subintervals of \((-1,1)\) to \(u_k(x)\) given by \(u_{k+1}=\mathcal T u_k\), where
\[
 (\mathcal T w)(x)=\inf_{\lambda\in\mathbb R}
      \log\int_{-1}^1 e^{w(y)+\lambda(y-x)}\,dy .
 \tag{3}
\]
Indeed \(u_k^N\le k\log3+\log2\) everywhere by the maximum one-step entropy. Inductively uniform convergence on compact subintervals and this bound give convergence of the partition sums and their first \(\lambda\)-derivatives for bounded \(\lambda\), uniformly in compact \(x\)-sets. The two discarded boundary strips can be made uniformly small, including the two grid endpoints by their single mesh weights. For \(x\) in a compact subinterval there are fixed positive-length target intervals a positive distance to its left and right with uniformly positive weights, by the inductive compact convergence. They force all minimizing multipliers into a common bounded interval, by comparison with the bounded partition sum at \(\lambda=0\). Strict convexity and continuity of the limiting moment equation identify the multipliers and give uniform compact convergence of the one-step kernels against continuous bounded tests. The limiting density is proportional to \(e^{u_k(y)+\lambda(y-x)}\) and is supported in the interior. Induction on the fixed number of transitions then gives convergence of the grid chain to this continuous-space chain; for the induction, restrict the current state to a compact interior interval of arbitrarily high limiting probability before using uniform kernel convergence. The Bernoulli terminal kernel extends continuously to the endpoints. Since \(T\) is fixed, the same convergence holds for the interpolated path. In what follows \(P^T\) denotes this fine-grid limit law with \(T-1\) continuous-density transitions and one terminal Bernoulli transition.

For later use, for any positive interior weight \(e^w\), the maximizing density \(q_w\) in (3) is the unique tilted mean-\(x\) density, since for any density \(q\) of mean \(x\),
\[
 H(q)+\int w\,dq=(\mathcal T w)(x)-D(q\Vert q_w),
 \qquad H(q)=-\int q\log q.
 \tag{4}
\]
This follows by substitution in the definition of relative entropy. We apply the finite-valued equality only to densities associated to the Bellman values and comparison functions below. Their log boundary behavior, proved next, makes all these integrals finite at each fixed interior starting point.

## 2. Uniform Bellman consistency up to the endpoints

Let \(\varphi(x)=\log\cos(ax)\), \(r(x)=a^{-1}\cos(ax)\), and define
\[
 h_0=0,\quad h_1=\varphi,\qquad
 h_m(x)=m\varphi(x)+c_m,\quad
 c_1=0,\quad c_{m+1}-c_m=\tfrac12\log\frac{2\pi}{m a^2}\quad(m\ge1).
\]
For \(m\ge1\) let \(\widetilde q_{m,x}\) optimize (3) with weight \(h_m\). Uniformly for all \(-1<x<1\), as \(m\to\infty\),
\[
 \|\mathcal T h_m-h_{m+1}\|_\infty=O(m^{-1/2}),\qquad
 E_{\widetilde q_{m,x}}[m(Y-x)^2]=r(x)^2+O(m^{-1/2}),
 \tag{5}
\]
and for some \(\theta>0\)
\[
             \sup_{m\ge1,\;-1<x<1}
             E_{\widetilde q_{m,x}}e^{\theta m(Y-x)^2}<\infty .
 \tag{6}
\]

Here is the endpoint-uniform Laplace estimate. The ratio of \(r(x)\) to the distance \(1-|x|\) is between \(2/\pi\) and \(1\). Write \(y=x+r(x)z\) and
\[
 \Psi_x(z)=\varphi(x)+r(x)z\varphi'(x)-\varphi(x+r(x)z).
\]
The normalized domain contains \((-1,1)\). We have \(\Psi_x(0)=\Psi'_x(0)=0\), \(\Psi''_x(0)=1\). On a fixed small interval \(|z|\le\eta\) the normalized third derivatives are uniformly bounded: \(r(x)^3|\varphi'''(x+r(x)z)|\) is bounded because the new boundary distance is comparable to \(1-|x|\). Hence \(\Psi_x(z)=z^2/2+O(|z|^3)\) there, with \(\Psi_x(z)\ge c z^2\) for suitably small fixed \(\eta\). Convexity then gives the global lower bound \(c\min(z^2,|z|)\) on its whole domain. Separately, \(-\varphi''\ge a^2\) gives \(\Psi_x(z)\ge a^2(y-x)^2/2\).

With \(w=\sqrt m\,z\), write the multiplier as \(-m\varphi'(x)+b\sqrt m/r(x)\). The normalized partition integral is
\[
 I_{m,x}(b)=\int_{\{x+r(x)w/\sqrt m\in(-1,1)\}}
            \exp[-m\Psi_x(w/\sqrt m)+bw]\,dw .
\]
Uniformly for \(|b|\le1\), it and its first two \(b\)-derivatives differ by \(O(m^{-1/2})\) from those of \(\sqrt{2\pi}e^{b^2/2}\). In \(|w|\le\eta\sqrt m\), the pointwise exponential discrepancy before the \(bw\) tilt is at most \(C m^{-1/2}|w|^3e^{-c w^2}\) by the Taylor and lower bounds. Outside, the convex lower bound gives \(m\Psi_x(w/\sqrt m)\ge c_\eta\sqrt m\,|w|\), so the tilted tails (and the corresponding Gaussian tails) are exponentially small even with either derivative. This proves the estimates. The derivative of \(\log I\) determines the normalized mean, so its zero lies between \(-1\) and \(1\) for large \(m\) and equals \(O(m^{-1/2})\) uniformly. Substitution in the partition formula gives
\[
 (\mathcal T h_m)(x)=m\varphi(x)+c_m+
           \log\!\left(\frac{r(x)}{\sqrt m}I_{m,x}(b)\right),
\]
and differentiating the normalized integral supplies its second moment. This proves (5). To prove (6), take \(\theta<a^2/4\), absorb \(\theta m(y-x)^2\) using half the global strong-concavity bound, and use the remaining half of \(\Psi_x\) for the same normalized quadratic/linear tail estimate. The normalized denominator is bounded below, and the finitely many small \(m\)'s have the trivial bounded-support bound.

The first step also has \(\|\mathcal T h_0-h_1\|_\infty<\infty\). If \(d=1-|x|\), an entropy-maximizing variable at that mean has entropy between \(\log(2d)\) (uniform on an interval of length \(2d\) next to the nearer endpoint) and \(1+\log d\) (relative entropy comparison with an exponential variable of mean \(d\) measured from that endpoint). These bounds differ from \(\varphi(x)\) by bounded constants. Since \(\mathcal T\) contracts uniform differences by its variational definition, and \(u_0-h_0\) is bounded, this proves
\[
                   \|u_k-h_k\|_\infty=O(1+\sqrt k).
 \tag{7}
\]
Every sup norm here and in (5) is over the open interval. In particular, the exact and reference transition densities at a fixed step have integrable products with the logarithmic singularity of either value function.

## 3. Small aggregate relative entropy identifies the exact optimizer

At step \(i\) of \(P^T\) with \(0\le i\le T-2\), there remain \(m=T-2-i\) continuous-density steps after the step. Let \(q_i\) be its true transition conditional on the present state, and use the reference optimizer \(\widetilde q_{m,X_{i/T}}\) of weight \(h_m\) (including \(m=0\)). Denote the conditional relative entropy by \(D_i=D(q_i\Vert\widetilde q_{m,X_{i/T}})\). Applying (4) and the true Bellman equation, then summing along the true path, telescopes the differences \(h_k-u_k\):
\[
 E_{P^T}\sum_{i=0}^{T-2}D_i
 \le \|h_{T-1}-u_{T-1}\|_\infty+\|u_0-h_0\|_\infty+
                   \sum_{m=0}^{T-2}\|\mathcal T h_m-h_{m+1}\|_\infty
       =O(\sqrt T).
 \tag{8}
\]
One does not require total variation convergence to the reference path law, nor derivative estimates on the true Bellman functions.

Fix \(\delta>0\), and only use steps before \(1-\delta\), so \(m\) is bounded below by a positive multiple of \(T\). Put \(\Delta=Y-x\) and \(Z=m\Delta^2\) at the current state. By (6) the reference log-moment generating function of \(Z-E_{\rm ref}Z\) is at most \(C\lambda^2\) for all sufficiently small \(|\lambda|\), uniformly. The entropy variational inequality and optimization of this small parameter imply
\[
      |E_q Z-E_{\rm ref}Z|\le C\big(\sqrt{D_i}+D_i\big).
\]
Also for any \(\epsilon>0\),
\[
 E_q[Z\mathbf1_{\{|\Delta|>\epsilon\}}]\le
                C\big(D_i+e^{-c m\epsilon^2}\big),
\]
by applying the same inequality at a fixed positive tilt to the tail variable and using (6) at a larger tilt. These moment comparisons are conditional on the present state. Divide by \(m\), sum, use (8) and Cauchy–Schwarz for \(\sum\sqrt{D_i}\). In \(L^1\) the predictable sum of per-step conditional variances, uniformly in its endpoint before \(1-\delta\), differs by \(o(1)\) from
\[
                           \sum_i \frac{r(X_{i/T})^2}{T-2-i}.
 \tag{9}
\]
The expected conditional Lindeberg sum from increments larger than any fixed \(\epsilon\) also tends to zero. The first claim uses (5); the difference between \(1/(T-2-i)\) and \(1/[T(1-i/T)]\) has negligible total on this compact time interval.

## 4. Time scaling and the terminal endpoint

On \([0,1-\delta]\) the processes are bounded martingales. The preceding bracket estimate gives tightness by the martingale stopping criterion: the expected bracket increment over a bounded stopping interval of length \(\eta\) is at most \(C_\delta(\eta+T^{-1})+o(1)\), because the total absolute variance error in (9) tends to zero in \(L^1\). The Lindeberg bound forces the largest jump there to vanish. Every subsequential limit solves the martingale problem with generator
\[
             \frac{r(x)^2}{2(1-t)}\partial_{xx}.
\]
For example, apply a bounded smooth test function at each discrete step. The first-order term has conditional mean zero; the second-order term uses (9); the summed Taylor remainder is bounded by a modulus-of-continuity constant times the total expected quadratic variation for small jumps, and by the Lindeberg term for larger jumps. Passing to a continuous limit yields the integral generator identity. Lipschitzness of \(r\) and boundedness of \(1/\sqrt{1-t}\) on each compact time interval give uniqueness for the martingale problem, hence convergence to (1) there.

Under the time change \(s=-\log(1-t)\) the limit is \(dZ_s=r(Z_s)dW_s\). The map \(z\mapsto \operatorname{arctanh}(\sin(az))\) transforms this to a diffusion on \(\mathbb R\) with unit volatility and bounded drift \(\tfrac12\tanh\), so the endpoints cannot be hit at finite \(s\). As a bounded martingale \(Z_s\) converges almost surely at infinity. Its limit cannot be in the interior: otherwise its quadratic variation \(\int_0^\infty r(Z_s)^2ds\) would diverge there, whereas its expectation is at most 1. This completes (1) continuously at time 1 with values \(\pm1\).

Finally for the discrete-time density model the terminal variable already has square 1. Doob's inequality at the grid time \(j/T\) gives
\[
 E_{P^T}\max_{j\le i\le T}|X_{i/T}-X_{j/T}|^2
                      \le 4E_{P^T}[1-X_{j/T}^2].
\]
First use compact-time convergence, then send \(j/T\) towards 1. The limiting right hand side tends to zero by the endpoint law proved above. This yields tightness and convergence on the whole closed time interval, including the final Bernoulli step and the linear interpolation. Together with §1 this is the claimed iterated limit. For the joint-sequence formulation choose \(N_T\) large enough at each fixed \(T\) to approximate \(P^T\) within \(1/T\) in a metric of weak convergence of paths.

## 5. Entropy boundary behavior and the half-time law

For fixed interior \(x\) and \(k/T\to 1-t>0\), the value estimate (7) and Stirling's formula give
\[
 \frac{u_k(x)+\tfrac12 k\log T-\tfrac12 k\log(2\pi)}{T}
 \ \longrightarrow\
 (1-t)\left[\log\frac{\cos(ax)}{a\sqrt{1-t}}+\tfrac12\right].
 \tag{10}
\]
The \(u_k\)'s in (10) are the lattice values after subtracting \(k\log N\) and taking the fine-grid limit. Differentiation verifies Aldous's \(e_t=\tfrac12\log(-e_{xx})\) with the fixed-horizon normalization in the interior. The limit diverges to \(-\infty\) at either spatial endpoint for \(t<1\). This is consistent with the diverging \(k\log N\) lattice normalization there, even though the raw entropy of the deterministic endpoint is zero. It is not the absorbing zero-boundary PDE used for a different continuum functional. Thus the possibility of early absorption for each finite lattice model does not select that absorbing PDE in this regime.

For an explicit one-time density let \(H(x)=\operatorname{arctanh}(\sin(ax))\), \(s=-\log(1-t)\), and let \(\mathcal B^{0,y}\) be a standard Brownian bridge of length \(s\) from 0 to \(y\). The density of \(H(X_t)\) at \(y\) is
\[
 \frac{e^{-y^2/(2s)}}{\sqrt{2\pi s}}\,
        \sqrt{\cosh y}\,e^{-s/8}\,
 E\exp\!\left[-\frac18\int_0^s
                       \operatorname{sech}^2(\mathcal B^{0,y}_u)\,du\right].
 \tag{11}
\]
Indeed its time-changed drift is \((\log h)'(y)\) for \(h(y)=\sqrt{\cosh y}\). Bounded-drift Girsanov and Itô applied to \(\log h\) give the path weight \(h(B_s)\exp[-\frac12\int_0^s h''(B_u)/h(B_u)\,du]\) against ordinary Brownian motion, with \(h''/h=\frac14(1+\operatorname{sech}^2)\). Condition on its endpoint to obtain (11). To get the half-time density of \(X\), set \(s=\log 2\), substitute \(y=H(x)\) and multiply by \(H'(x)=1/r(x)\). For the original win probability \((1+X)/2\), apply the affine density change. The formula evaluates the already identified fixed-horizon diffusion; it is supplied to answer the half-time part, not as a separate priority claim.