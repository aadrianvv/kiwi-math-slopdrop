# Sequential spectral estimation from Poisson edge arrivals

Research manuscript. The precise question is on [David Aldous's June 2015 slides, pp. 19–20](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/1272/files/2020/01/2015_Presentation_Aldous.pdf#page=19): stop observing edge meetings so that the gap computed from empirical rates is relatively accurate uniformly over the true weights. We give such a rule, a simultaneous spectral guarantee for every later time, and matching worst-case **order** of the normalized expected stopping time even against arbitrary estimators. This is not the later medium-time restricted giant-component question in [Aldous–Li, §4.1](https://www.stat.berkeley.edu/~aldous/Papers/aldous_li.pdf#page=15), nor is it an assertion about posterior concentration.

## 1. Observation model and stopping rule

On $n\ge2$ known vertices take finite deterministic rates $a_e\ge0$ on unordered pairs, with connected positive support. There are no quantitative upper or lower rate assumptions. Observe independent Poisson counting processes $N_e(t)$ of these rates, starting at zero. In the absence of known restrictions set $\mathcal P$ equal to all pairs; more generally one may be supplied with any fixed set of allowed pairs containing every positive-rate pair.

Put $b_{ij}=e_i-e_j$, and use the positive, unnormalized Laplacian on counting measure:
$$
 L=\sum_e a_e b_e b_e^*,\qquad Y_t=\sum_e N_e(t)b_e b_e^*,\qquad
 \lambda=\lambda_2(L)>0 .
$$
Eigenvalues are increasing from the constant mode. Write $\mathcal H=\mathbf1^\perp$. For any connected Laplacian $B$ define
$$
 \rho(B)=\max_{e\in\mathcal P} b_e^* (B|_{\mathcal H})^{-1} b_e
$$
and put $\rho(B)=+\infty$ if disconnected. With all pairs allowed this is the effective-resistance diameter. The unknown $R=\rho(L)$ satisfies $0<R\le2/\lambda$. Importantly, the observed quantity uses the **count** matrix, not the rate matrix. Given $0<\epsilon\le1/8$ and $0<\delta\le1/4$, let
$$
 h=8\epsilon^{-2}\log(3n/\delta),\qquad
 T=\inf\{t\ge0:\rho(Y_t)\le1/h\}.
 \tag{1}
$$
It is a stopping time: the statistic is adapted, piecewise constant and nonincreasing by the order-reversing property of inversion on $\mathcal H$. It uses neither $R$ nor $\lambda$.

**Theorem 1.** The rule is almost surely finite and positive, and
$$
 \mathbb ET\le(2h+2)R,\qquad
 \mathbb P\left((1-\epsilon)L\preceq Y_t/t\preceq(1+\epsilon)L
                    \text{ for every }t\ge T\right)\ge1-\delta .
 \tag{2}
$$
Consequently the empirical gap $\widehat\lambda(T)=\lambda_2(Y_T)/T$ has relative error at most $\epsilon$ with probability at least $1-\delta$. This also holds simultaneously for all nonzero ordered eigenvalues at all later times, by min-max. In particular $\lambda\mathbb ET\le4h+4$. No computation-time bound is asserted. If cost is measured by total arrivals, their expected number through $T$ is $(\sum_e a_e)\mathbb ET$ by the stopped Poisson martingale, first at $T\wedge k$ and then by monotone convergence.

**Theorem 2.** Suppose any rule, potentially randomized independently of the observations, stops at a stopping time $\tau$ and reports any scalar $\widetilde\lambda$ measurable at that time. It may know the support. If the probability of finite stopping and relative error at most $\epsilon$ is at least $1-\delta$ for **every** connected choice of rates, then
$$
 \sup_{a}\lambda\,\mathbb E_a\tau
 \ \ge\ \frac{1}{512}\epsilon^{-2}\log(n/\delta).
 \tag{3}
$$
Indeed this lower bound holds at one fixed unit-gap star experiment (a single edge of rate $1/2$ if $n=2$), using only alternatives on the same support. No extra side information about the rates is supplied. Equations (2)–(3) give matching minimax order for normalized time; neither a sharp numerical constant nor instance-optimality on every graph is claimed.

## 2. Time-uniform matrix estimate

We include a proof to specify the continuous-time filtration and constants. Whitening by the true Laplacian is for analysis only. Inverse powers refer to $\mathcal H$. Write
$$
 S_t=R^{-1}L^{-1/2}Y_t L^{-1/2},\qquad
 X_e=R^{-1}L^{-1/2} b_e b_e^* L^{-1/2}.
$$
Every possible jump satisfies $0\preceq X_e\preceq I$ by the definition of $R$. Moreover
$\sum_e a_e X_e=I/R$. For each real $\theta$ the process
$$
 M_\theta(t)=\exp\big(-(e^\theta-1)t/R\big)\operatorname{tr}\exp(\theta S_t)
 \tag{4}
$$
is a nonnegative supermartingale starting at $n-1$.

To see this, for self-adjoint $H$ and $0\preceq X\preceq I$ one has
$$
 \operatorname{tr} e^{H+\theta X}
 \le \operatorname{tr} e^H+(e^\theta-1)\operatorname{tr}(X e^H).
 \tag{5}
$$
This is also immediate from Golden–Thompson and scalar convexity. For a direct verification put $K=H+s\theta X$, $G(s)=\operatorname{tr}(X e^K)$. Differentiation of the exponential series gives
$$
 (\operatorname{tr} e^K)'=\theta G(s),\qquad
 G'(s)=\theta\int_0^1\operatorname{tr}\big(X e^{uK}X e^{(1-u)K}\big)\,du .
$$
In an eigenbasis of $K$ the integrand is a sum of $|X_{ij}|^2 e^{u\kappa_i+(1-u)\kappa_j}$. Convexity bounds it by $\operatorname{tr}(X^2 e^K)\le G(s)$. Thus $G(s)\le e^{\theta s}G(0)$ for $\theta>0$, with the reverse inequality for $\theta<0$. Integrating $\theta G(s)$ proves (5) in both directions.

Let $\alpha=\sum_e a_e$. On each future interval, conditional on the past and the number of arrivals, the marks are iid with probabilities $a_e/\alpha$. By (5) one further mark multiplies the conditional expected trace by at most $1+(e^\theta-1)/(\alpha R)$, since the mean jump is $I/(\alpha R)$. Iterating and averaging the Poisson number of marks of mean $\alpha\,\Delta t$ proves (4), including integrability. The nonnegative supermartingale maximal inequality
$\mathbb P(\sup_{t\ge0}M_\theta(t)\ge c)\le(n-1)/c$
applies by finite time grids, right-continuity and monotone limits (first use any smaller threshold to include equality).

For $s>0$ put $J(s)=s-1-\log s$. The stopping criterion is sandwiched by extremal eigenvalues of $S_t$:
$$
 \lambda_{\min}(S_t)\ge h\ \Longrightarrow\ T\le t
 \ \Longrightarrow\ \lambda_{\max}(S_t)\ge h .
 \tag{6}
$$
For the first implication $Y_t\succeq hR L$ on $\mathcal H$ suffices by inversion. For the second choose an allowed pair $e$ attaining $R$. Set $v=L^{-1}b_e/\sqrt R$, so $v^*Lv=1$ and $|b_e^*v|^2=R$. With $T\le t$, the observed matrix is connected and Cauchy–Schwarz gives
$$
 R\le (b_e^*Y_t^{-1}b_e)(v^*Y_t v)\le (v^*Y_t v)/h .
$$
Testing $S_t$ on the unit vector $L^{1/2}v$ gives the second implication. This argument does not require that the attaining pair have positive true rate.

At $t=shR$ use (4) with $\theta=\log(1/s)$ and (6). The relevant extremal eigenvalue on the indicated event makes $M_\theta(t)\ge e^{hJ(s)}$, whence
$$
 \begin{array}{ll}
 \mathbb P(T\le shR)\le(n-1)e^{-hJ(s)}, &0<s<1,\\
 \mathbb P(T> shR)\le(n-1)e^{-hJ(s)}, &s>1 .
 \end{array}
 \tag{7}
$$
In particular, for $s\ge2$, $J(s)\ge1-\log2+(s-2)/2$. Integrating the second tail gives
$$
 \mathbb ET\le R\big(2h+2(n-1)e^{-h(1-\log2)}\big)\le(2h+2)R .
$$
The first arrival is almost surely positive, proving positivity as well.

For the all-future guarantee use $\theta=\log(1+\epsilon)$ for the upper bound and $\theta=\log(1-\epsilon)$ for the lower. A violation at any $t\ge hR/2$ implies for the respective sign
$$
 M_\theta(t)\ge
  \exp\left(\frac{t}{R}
    \left[(1\pm\epsilon)\log(1\pm\epsilon)\mp\epsilon\right]\right)
  \ge e^{h\epsilon^2/8}.
$$
Indeed the bracket is at least $\epsilon^2/4$ by the second derivative of $z\log z-z+1$ on $[1-\epsilon,1+\epsilon]$. By the maximal inequality the total probability of such a violation is at most $2(n-1)e^{-h\epsilon^2/8}$. The early event $T<hR/2$ costs at most $(n-1)e^{-h(\log2-1/2)}$ by (7), and $\log2-1/2\ge\epsilon^2/8$. These bounds sum to at most $\delta$. Congruence with $L^{1/2}$ converts the matrix bounds to (2). In particular no fixed-time concentration estimate was applied at a random time without justification.

## 3. Minimax lower bound for every stopping rule

For $n\ge3$ let the null law $P_0$ be that of the star on $m=n-1$ leaves, all rates one. The true gap is one: the leaf contrasts have eigenvalue one, while the remaining nonconstant eigenvalue is $n$. For alternative $P_i$ replace only rate $i$ by $r=1-4\epsilon\ge1/2$. Its gap is at most $1-2\epsilon$. Indeed use a unit contrast with central coordinate zero, value $\sqrt{(m-1)/m}$ on leaf $i$ and value $-1/\sqrt{m(m-1)}$ on all other leaves. The decrease in its quotient is $4\epsilon(m-1)/m\ge2\epsilon$. This test works even if $\epsilon$ is much smaller than $1/n$. For $n=2$ use the single null rate $1/2$ and alternative $r/2$; the null gap is again one and the alternative gap is $r$.

Under $P_0$ the event $B=\{\tau<\infty,\ \widetilde\lambda\ge1-\epsilon\}$ has probability at least $1-\delta$, while each $P_i(B)\le\delta$ because $(1+\epsilon)(1-2\epsilon)<1-\epsilon$. The independent random seed, if used, can be included at time zero in all laws. If $\mathbb E_0\tau=\infty$ we are done.

**Confidence cost.** Write $a$ for the null rate on the changed edge ($1$ or $1/2$). Up to deterministic time $s$ the log likelihood of $P_0$ against $P_i$ is
$$
 -N_i(s)\log r+a(r-1)s .
$$
For the bounded stop $\tau\wedge s$ the likelihood ratio is the same expression exponentiated at the stop, by optional sampling of the density martingale. Therefore relative entropy on that stopped sigma-field is
$$
 a(r-1-\log r)\mathbb E_0(\tau\wedge s)
 \le 16\epsilon^2\mathbb E_0\tau ,
$$
using the compensated Poisson martingale and $r-1-\log r\le(1-r)^2/(2r)$. The event $B_s=B\cap\{\tau\le s\}$ belongs to this sigma-field. Data processing to its indicator and $s\to\infty$ give
$$
 16\epsilon^2\mathbb E_0\tau
  \ge(1-2\delta)\log((1-\delta)/\delta)
  \ge\tfrac14\log(1/\delta).
 \tag{8}
$$
Here binary relative entropy is minimized for the least separated admissible probabilities $1-\delta,\delta$, and the last inequality uses $\delta\le1/4$.

**Dimension cost.** For $m=n-1\ge2$ let $\bar P=m^{-1}\sum_{i=1}^m P_i$ and now use a deterministic horizon $s=(\log m)/(32\epsilon^2)$. On the entire data through $s$, the likelihoods $L_i=dP_i/dP_0$ for distinct changed leaves are independent under $P_0$, of mean one and second moment $\exp((1-r)^2s)=\sqrt m$ by the Poisson mgf. Thus
$$
 \chi^2(\bar P\,\|\,P_0)=(\sqrt m-1)/m\le1/4 ,
 \qquad \|\bar P-P_0\|_{\rm TV}\le1/4
$$
on that deterministic-horizon experiment. Since $P_0(B_s)\ge1-\delta-P_0(\tau>s)$ and $\bar P(B_s)\le\delta$, it follows that $P_0(\tau>s)\ge3/4-2\delta\ge1/4$. Consequently
$$
 \mathbb E_0\tau\ge(\log m)/(128\epsilon^2)
             \ge(\log n)/(256\epsilon^2).
 \tag{9}
$$
No assumption that $\tau$ is deterministic, or that the estimator discards information such as arrival times, was made. Combining (8)–(9) proves (3) for $n\ge3$. For $n=2$, (8) alone suffices since $\delta\le1/4$. The lower bound concerns estimation of the **gap alone**, and hence applies also to the stronger spectral task.

## 4. Scope and neighboring work

The whitening and exponential-supermartingale methods are standard, not claimed as new. Compare [Spielman–Srivastava, Theorem 1](https://arxiv.org/pdf/0803.0929#page=2) on sampling a known graph by effective resistance and [Howard–Ramdas–McAuliffe–Sekhon](https://arxiv.org/abs/1808.03204) on time-uniform Chernoff methods. Recent [uniform-edge spectral sampling for clustering](https://arxiv.org/abs/2510.12669) addresses a different spectral objective. Here the true arrival rates are unknown, the sampling law is imposed externally, and the threshold uses the growing observed multigraph. The statement combines an observable stopping criterion, all-future relative error, expected observation time and an order-matching lower bound against arbitrary estimates.

[Aldous's 2016 talk, p. 11](https://www.stat.berkeley.edu/~aldous/Talks/newton_2016.pdf#page=11) singles out an earlier-time regime where the observed graph need not yet be connected. Our stopping rule necessarily waits for connectivity. It does **not** address that later restricted-subset formulation or establish a result at bounded time for every growing graph. This distinction is important even though the 2015 empirical-gap stopping question is answered as stated. No priority certification is implied.
