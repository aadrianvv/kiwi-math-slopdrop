# Avoiding the bottom ranks

A tagged Brownian motion of variance rate $\rho>0$ competes with $n$ standard Brownian motions on the line. All are independent. From distinct starting points with the tag outside the bottom $k$, write $\gamma_{n,k}(\rho)$ for the exponent of avoiding the bottom $k$ up to time $t$, meaning the survival probability is $t^{-\gamma_{n,k}(\rho)+o(1)}$ for fixed population. Reflecting the line, we equivalently require the tag to stay below the $k$th highest rival. In particular $k=1,\rho=1$ gives the [laggard problem](p10a-laggard.md) with $N=n+1$. See [comparison notes](supporting/laggard/bottom-prior.md) for prior results on rank families and extreme order statistics.

For **every sequence** $1\le k=k_n=o(n)$ and fixed $\rho>0$, set
$$
          b=\overline\Phi^{-1}(k/n),\qquad p=\overline\Phi(b/\sqrt\rho)
$$
using the standard Gaussian upper tail. Then
$$
          \boxed{\displaystyle
          \gamma_{n,k}(\rho)\sim\frac{b^2p}{2\rho} C_{k,\rho}.}       \tag{1}
$$
The constants below obey
$$
 \frac{c_\rho}{k}\le
 C_{k,\rho}-\frac{\Gamma(k+1/\rho)}{k^{1/\rho}\Gamma(k)}
             \le\frac{A_\rho}{\sqrt k}                                  \tag{2}
$$
for $0<c_\rho\le A_\rho<\infty$. The bounds in (2) are for the limiting constants, with no assertion of a uniform remainder in (1). Thus $C_{k,\rho}\to1$ as $k\to\infty$. For equal diffusivities and growing $k=o(n)$ the exponent is asymptotic to $(k/n)\log(n/k)$. For every fixed $k$ there is a strictly larger coefficient at equal diffusivities.

## The constants

Start a Poisson cloud of points $x_i$ on the line with intensity $e^{-x}dx$ and attach independent standard Brownian motions $B_i$. Let $Z_k(s)$ be the exponential of the $k$th highest value among $x_i+B_i(s)-s/2$, and write $Y_k(s)=1/Z_k(s)$. These processes are stationary, by the Poisson displacement theorem, and continuous since only finitely many paths exceed any fixed threshold in a bounded window, while the initial top $k$ paths provide a finite random floor. At each time $Y_k$ is the $k$th point of a unit-rate Poisson process on $(0,\infty)$ and has the gamma law of shape $k$, rate one.

Take an independent standard Brownian motion $B$, and put $\alpha=1/\rho$,
$$
 W(s)=\frac{\sqrt\rho B(s)-s/2}{\rho},\qquad
 V_k(s)=(Y_k(s)/k)^\alpha,\qquad V_\infty(s)=1 .
$$
Define
$$
 H_j(L)=\mathbf E\sup_{0\le s\le L} e^{W(s)}V_j(s),\qquad
 C_{j,\rho}=2\rho\lim_{L\to\infty}H_j(L)/L
           =2\rho\inf_{L>0}H_j(L)/L,                                  \tag{3}
$$
where $j$ is a fixed positive integer or $\infty$. The functions are finite, using the initial top $j$ paths when $j$ is finite and Gaussian supremum tails. Subadditivity follows by splitting the interval, stationarity of $V_j$, independent increments of $W$, and $\mathbf E e^{W(L)}=1$. Monotonicity then gives the limit. Brownian scaling and drift change at first hits give
$$
 H_\infty(L)=1+\mathbf E\sup_{0\le u\le L/\rho}(B(u)+u/2)
            =L/(2\rho)+O(1+\sqrt{L/\rho}),
$$
as in [the laggard proof, §5](p10a-laggard.md). Thus $C_{\infty,\rho}=1$. Using a maximizing time of $W$, independent of $V_j$, gives $C_{j,\rho}\ge\mathbf E V_j(0)>0$.

## Short windows

Use independent stationary unit-variance Ornstein–Uhlenbeck processes with correlation $e^{-|u|/2}$, scaling the tag by $\sqrt\rho$. Let $P_n(T)$ be the probability of the reflected tag reaching or exceeding the $k$th highest rival sometime in $[0,T]$. Work along any subsequence where $k=j$ is fixed or $k\to j=\infty$. We prove
$$
                    P_n(L/b^2)/p\longrightarrow H_j(L).                  \tag{4}
$$
After multiplying all heights by $e^{u/2}$ and setting $s=b^2(e^u-1)$, the centered rival heights on the new scale are
$$
                b(G_i-b)+B_i(s),\quad 1\le i\le n,
$$
with independent standard normals $G_i$ and fresh independent Brownian motions. Write $R_n(s)$ for their $k$th largest value and $D=L+1$. Uniformly on $[0,D]$ in the sense of weak convergence of continuous processes,
$$
 R_n(s)\Rightarrow
 \begin{cases}
 s/2+\log(j Z_j(s)), & j<\infty,\\
 s/2, & j=\infty .
 \end{cases}                                                         \tag{5}
$$
Indeed the initial density multiplied by $n/k$ is
$$
              \frac{n\varphi(b)}{kb}e^{-x-x^2/(2b^2)}\to e^{-x},
$$
where $\varphi$ is the normal density. For fixed $k$ this yields a marked Poisson limit of intensity $k e^{-x}dx$, hence the shift by $\log k$. Truncation to bounded starting heights works as in [the laggard proof, §3](p10a-laggard.md). In detail the expected number from below $-A$ reaching $-R$ is at most $Ck\int_A^\infty e^x\Pr(\sup_{s\le D}B(s)\ge x-R)dx$, and those starting above $A$ have mean $O(k e^{-A})$. The initial top $k$ paths stay above $-R$ with probability tending to one as $R\to\infty$ by tightness and continuity. On a bounded range, condition on the count and attach Brownian paths, applying the continuous order statistic with an added floor.

For $k\to\infty$, subtract $s/2$ from each path. On a fixed subinterval of length $h$, the counts exceeding level $x$ somewhere and throughout, divided by $k$, converge in probability respectively to
$$
 e^{-x}\mathbf E e^{\sup_{v\le h}(B(v)-v/2)},\qquad
 e^{-x}\mathbf E e^{\inf_{v\le h}(B(v)-v/2)} .
$$
Indeed integrate the preceding density against the crossing probabilities by dominated convergence, using its bound $C e^{-x}$ in the starting variable and the Gaussian supremum tail. The Brownian factor accumulated before the subinterval has exponential mean one. The binomial variances after division are $O(1/k)$. For any $\epsilon>0$ use $x=\epsilon$ for the first count and $x=-\epsilon$ for the second. For small fixed $h$ the limits straddle one strictly, with the first smaller. A finite partition proves uniform convergence in probability.

For either regime the negative part of $\inf_{s\le D}R_n(s)$ has bounded exponential moments of every fixed order uniformly for large $n$. Here is a bound avoiding any dependence on the maximum displacement among the initial top $k$. For $y_0\le y\le2b^2$ count rivals starting at scaled height at least $-y/2$ whose Brownian increment stays above $-y/2$ throughout. Their mean is at least
$$
               c_D n\overline\Phi(b-y/(2b))\ge c_D k e^{y/4},
$$
by the lower Gaussian hazard bound on $[0,b]$. Choose $y_0$ large enough that this is at least $2k$. The probability of fewer than $k$ such paths is at most $\exp(-c'_D k e^{y/4})$. Up to $y=3b^2$ use monotonicity beyond $2b^2$. For $y\ge3b^2$ an individual path fails the same two requirements with probability at most $C_D e^{-c_D y^2/b^2}$ by normal tails and reflection. At least $n/2$ failures would be needed, costing at most $\exp(-c'_D n y^2/b^2)$ for large $n$ by the union bound. Integration proves the claim.

Finally set $L_n=b^2(e^{L/b^2}-1)$ and $S_n=\sup_{s\le L_n}(\sqrt\rho B(s)-R_n(s))$. Integrating the independent initial tag gives
$$
             P_n(L/b^2)=\mathbf E\overline\Phi((b-S_n/b)/\sqrt\rho).
$$
The ratio of the tail at argument $(b-y/b)/\sqrt\rho$ to $p$ converges locally uniformly to $e^{y/\rho}$ and is bounded by $e^{C_\rho y_+}$ for large $n$ by monotonicity of the normal hazard and Mills' ratio. The moment bound gives uniform integrability. This proves (4) and explains the power $1/\rho$ on both the tag factor and the rival threshold.

## From windows to survival

The spectral comparison from [§2 of the laggard proof](p10a-laggard.md) is unchanged:
$$
         1-e^{-\gamma T}\le P_n(T)\le1-e^{-\gamma T}+2\gamma,
               \qquad \gamma=\gamma_{n,k}(\rho).                       \tag{6}
$$
Indeed after standardizing the tag the open survival cone lies below the Lipschitz graph of the scaled $k$th order statistic and is connected. The Mehler kernel, positive ground state argument, Gaussian spectral gap and logarithmic time change all apply in these standardized coordinates. Triple ties are polar and a single tie is followed immediately by crossings.

For completeness let $v=P_n(L/b^2)$. Gaussian hypercontractivity in [§4 of that proof](p10a-laggard.md) bounds the joint hitting probability on two such windows with gap $s$ by $v^{1+\tanh(s/4)}$. This uses only the free stationary process and the window probabilities. As $\log(1/v)\sim b^2/(2\rho)$ by (4), for gaps $s\le T$ this is at most $v\exp(-c_{T,\rho}b^2s)$. Covering $[0,T]$ by adjacent windows gives
$$
 \limsup_n P_n(T)/(Tb^2p)\le H_j(L)/L.
$$
Using instead windows with gaps $g/b^2$ and subtracting the pair probabilities gives
$$
 \liminf_n P_n(T)/(Tb^2p)\ge
 \frac{H_j(L)}{L+g}\left(1-\frac{e^{-c_{T,\rho}g}}{1-e^{-c_{T,\rho}(L+g)}}\right).
$$
Take $g=\sqrt L$ and $L\to\infty$. Since $b^2p\to0$, (6) now bounds $\gamma/(b^2p)$ asymptotically between $\frac{T}{T+2} C_{j,\rho}/(2\rho)$ and $C_{j,\rho}/(2\rho)$. Send $T\to\infty$. With (2), this proves (1) on every subsequence of either kind, hence in general.

## Quantitative strictness

We prove the lower bound in (2). Set $\delta=\rho/k^2$. The rival process satisfies
$$
      \mathbf E\big(e^{-4/k}V_k(\delta)-V_k(0)\big)_+\ge c_\rho/k .    \tag{7}
$$
Indeed, condition on $Y_k(0)=y\in[k/2,2k]$, an event of probability bounded below by the gamma law and concentration for large $k$. In reciprocal coordinates the initial points beyond $y$ form an independent rate-one Poisson process. Each point is multiplied by an independent copy of $e^{-B(\delta)+\delta/2}$. The point at $y$ moves beyond $y e^{5\rho/k}$ with probability bounded below in terms of $\rho$. The mean number of points initially beyond $y$ moving below that threshold is
$$
 y\,\mathbf E\left(e^{5\rho/k+B(\delta)-\delta/2}-1\right)_+
 \le C_\rho y/k .
$$
This bound follows from $|e^u-1|\le |u|e^{|u|}$. By Poisson thinning there is probability bounded below that none does so, independently of the point at $y$. Only $k-1$ smaller initial points remain. On this event $Y_k(\delta)\ge y e^{5\rho/k}$, which gives (7).

Let $M=\sup_{s\le L} W(s)$, and choose a maximizing time $\sigma$ measurably from $W$. For $1\le m\le\lfloor kL/(4\rho)\rfloor$, let $\tau$ be the first hit of $a=m/k$ by $W$. The probability of $\tau\le L-2\delta$ is at least $e^{-a}/2$ for large $L$, by changing the drift to $+1/(2\rho)$ at the hit and using the Gaussian law at $L-2\delta$. Thereafter require
$$
 \sup_{0\le u\le2}\left|k(W(\tau+\delta u)-a)+u\right|<1/4
$$
and require $W$ to remain below $a$ after $\tau+2\delta$. The tube has probability bounded below uniformly in $k$, since the rescaled increment is standard Brownian motion with drift $-1/(2k)$, and Brownian full support gives a uniform bound over this compact family of drifts. The second requirement, conditional on the tube, has probability at least $1-e^{-7/(4k)}$ by the negative drift hitting law. Thus the combined event has probability at least $c e^{-a}/k$.

On this event $a\le M<a+1/k$, so these events for different $m$ are disjoint. Also $\tau\le\sigma\le\tau+\delta$, hence $\sigma+\delta\le L$ and $W(\sigma+\delta)\ge M-4/k$. In the conditional expectation given $W$, using both $\sigma$ and $\sigma+\delta$ improves the baseline $e^M\mathbf E V_k(0)$ by at least $c_\rho e^M/k$ by (7) and stationarity. Summing over $m$ gives an improvement of at least $c'_\rho L/k$ for large $L$. This proves the claimed lower bound by (3).

## A uniform upper estimate for the constants

We show
$$
           \mathbf E\sup_{0\le s\le1}(V_k(s)-1)_+
                       \le A_\rho/\sqrt{k}.                             \tag{8}
$$
To that end let $N_z(s)$ count the reciprocal points at most $z$ at time $s$. For $z\ge1$ we first establish
$$
        \left\|\sup_{0\le s\le1}|N_z(s)-z|\right\|_6\le C\sqrt z.        \tag{9}
$$
At any fixed time this is the sixth centered moment estimate for a Poisson variable of mean $z$. In an interval of length $h\le1$, the number of paths whose membership can change relative to the start is bounded by the count of paths hitting the threshold in the interval. This count is Poisson with mean
$$
 z\,\mathbf E\left(\sup_{v\le h}e^{B(v)-v/2}
                  -\inf_{v\le h}e^{B(v)-v/2}\right)\le C z\sqrt h
$$
by Brownian scaling and Gaussian supremum tails. This follows by marking the Poisson cloud at the interval start and integrating the possible reciprocal starting positions. The difference of the endpoint counts is the difference of two independent Poisson crossing counts with equal means by stationarity. Thus if $z\sqrt h\ge1$ its $L^6$ norm is at most $C\sqrt{z\sqrt h}$, by the centered sixth moment $\lambda+25\lambda^2+15\lambda^3$ of a Poisson variable with mean $\lambda$.

Use dyadic intervals at levels $0\le r\le R=\lfloor2\log_2 z\rfloor$. The $L^6$ norm of the largest absolute endpoint increment at level $r$ is at most
$$
        C 2^{r/6}\sqrt{z 2^{-r/2}}= C\sqrt z\,2^{-r/12}.
$$
Summing controls all finest-grid values relative to time zero, by binary expansion. Inside the finest intervals use the largest threshold-hit count, with norm $O(2^{R/6})$ since each has bounded Poisson mean. This gives (9). One can equally use the measurable sum of these finite-grid maxima and hit counts as a majorant.

For $1<u\le2$, (9) yields
$$
      \Pr\left(\sup_{s\le1}Y_k(s)>ku\right)
          \le \min(1,C k^{-3}(u-1)^{-6}).
$$
For $u\ge2$ count only paths staying below $ku$ in reciprocal coordinates throughout $[0,1]$. Their count is Poisson of mean $c_0ku$, where $c_0=\mathbf E\inf_{s\le1}e^{B(s)-s/2}>0$. Thus for $u\ge2/c_0$ the displayed probability is bounded by $e^{-c ku}$ by a Poisson lower-tail bound. In between, use the estimate at $u=2$. Integrating against $\alpha u^{\alpha-1}du$ from one to infinity proves (8).

Finally bound the excess of $H_k(L)$ over $H_\infty(L)$ by summing $\sup e^W\sup(V_k-1)_+$ on consecutive unit intervals. Each has expectation at most $H_\infty(1) A_\rho/\sqrt k$ by independence, stationarity and $\mathbf E e^{W(s)}=1$. Hence $C_{k,\rho}\le1+O_\rho(k^{-1/2})$. Since $\mathbf E V_k(0)=\Gamma(k+\alpha)/(k^\alpha\Gamma(k))=1+O_\rho(1/k)$ by Stirling's formula, this proves the second half of (2).

For the leading correction to the constants in (2) see [the expansion as the number of ranks grows](supporting/laggard/crossover.md).
