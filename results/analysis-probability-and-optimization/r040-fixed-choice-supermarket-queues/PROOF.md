# Fixed-choice supermarket queues throughout heavy traffic with diverging spare capacity

There are $n$ unit-rate exponential servers with separate unlimited queues. A Poisson stream of rate $n\lambda$ arrives, $0<\lambda<1$. Each arrival samples a fixed number $d\ge2$ of servers independently and uniformly with replacement, and joins a shortest sampled queue. All service clocks, samples and arrivals use independent randomness. We work in stationarity, counting jobs in service. Let $S_i$ be the fraction of queues with at least $i$ jobs, $S_0=1$, and put
$$
 \epsilon=1-\lambda,\qquad s=n\epsilon,\qquad
 q_i=\lambda^{(d^i-1)/(d-1)}\quad (i\ge0).
$$
Thus $s$ is the spare capacity of the system, equal to the expected number of idle servers.

**Theorem.** Uniformly for $1/2\le\lambda<1$ and $s$ sufficiently large depending only on $d$,
$$
 \sum_{i\ge1}\mathbb E|S_i-q_i|\le \frac{C_d}{\sqrt s},
 \qquad
 \sup_{i\ge1}\frac{\mathbb E|S_i-q_i|}{1-q_i}\le \frac{C_d}{\sqrt s}.       \tag{1}
$$
In addition
$$
 0\le \mathbb E S_i-q_i\le C_d\,d^i/n,\qquad
 \sum_{i\ge1}d^{-i}\operatorname{Var}(S_i)\le\frac{1}{n(d-1)}.             \tag{2}
$$
The first bound in (1) is an expected Wasserstein-1 bound for the empirical queue-length law against the explicit mean-field law, by the integer tail formula. The second gives relative accuracy even for the short-queue deficits. The supremum is outside the expectation.

These estimates give the stationary profile and short-queue limits conjectured by [Eschenfeldt and Gamarnik, §3](https://arxiv.org/abs/1610.03522), with the lattice phase retained. See [source notes](PRIOR.md) for the scope.

**Sharpness.** For the same range of parameters,
$$
  \inf_{w\in\mathbb R}\mathbb E\left|\sum_{i\ge1} S_i-w\right|
       \ge c_d/\sqrt{s}.
$$
Thus the expected Wasserstein-1 bound is optimal in order even against arbitrary deterministic queue-length laws with finite mean. Along any sequence $n\to\infty$ with $\lambda_n\uparrow1$, convergence to zero in expected Wasserstein-1 distance to the explicit mean-field law holds **if and only if** $n(1-\lambda_n)\to\infty$.

## Consequences

Suppose $\eta_n\to\infty$, $\eta_n(1-\lambda_n)\to\beta\in(0,\infty)$ and $n(1-\lambda_n)\to\infty$. This allows every power $\eta_n=n^\alpha$ with $0<\alpha<1$. For any fixed $\rho>d$ we have
$$
 \mathbb E\sum_{i\ge1}\rho^{-i}
  \left|\eta_n(1-S_i)-\beta\frac{d^i-1}{d-1}\right|\longrightarrow0.      \tag{3}
$$
Indeed $1-q_i\le\epsilon(d^i-1)/(d-1)$ and (1) gives convergence termwise with a summable majorant. Even for varying $i\ge1$ with $d^i=o(\eta_n)$ the ratio of $\eta_n(1-S_i)$ to the proposed deterministic value tends to one in $L^1$.

If $i=\lfloor\log_d\eta_n\rfloor+k$ for fixed integer $k$ and $\{\log_d\eta_n\}\to\theta$, then
$$
           S_i\ \longrightarrow\ \exp[-\beta d^{k-\theta}/(d-1)]
                  \quad\text{in } L^1 .                            \tag{4}
$$
This follows by expanding $\log\lambda_n$. More generally the expected fraction outside $\log_d\eta_n\pm\omega_n$ vanishes for every $\omega_n\to\infty$. It is a statement about almost all queues, without asserting a uniform bound on the longest or shortest queue. The stationary mean jobs per queue equals $\sum_{i\ge1}q_i+O_d(s^{-1/2})$. The number of jobs seen at the selected queue by an arrival has tails $\mathbb E S_i^d$ by Poisson sampling, so these too are approximated in summed absolute error by $q_i^d$ with the same order bound.

## 1. Association and a covariance budget

Write $\mu_i=\mathbb E S_i$, $v_i=\operatorname{Var}(S_i)$ and $W_i=\sum_{j\ge i} S_j$. All needed stationary moments are finite. Indeed for queue lengths $Q_a$ take $V=\sum_a e^{c Q_a}$ with $0<c<-\log\lambda$. A selected queue is no longer than the first sample, so the generator satisfies
$$
 \mathcal L V\le [\lambda(e^c-1)+(e^{-c}-1)]V+n(1-e^{-c}).
$$
The coefficient is negative, the rates are bounded and the countable chain is irreducible (all samples may coincide). The Foster–Lyapunov criterion gives positive recurrence and finite stationary mean of $V$.

The stationary occupancy vector is associated, meaning any two bounded increasing functions of it have nonnegative covariance. Here is a direct argument. In the coordinatewise order on $(S_i)$, couple chains using common ranks among the sorted queues for the sampled servers and for potential services. For arrivals add a job to the lowest sampled rank in ascending order, and for potential services remove a job from a uniformly chosen rank if nonempty. These operations preserve order. In fact occupancy order is the same as coordinatewise order on sorted lengths, and updating the same rank then sorting preserves it. Thus the semigroup $P_t$ preserves increasing functions. For bounded increasing $f,g$, differentiating $P_{t-u}[(P_u f)(P_u g)]$ gives
$$
 P_t(fg)-(P_tf)(P_tg)=\int_0^t P_{t-u}\Gamma(P_u f,P_u g)\,du ,
$$
where $\Gamma(h,k)$ is the sum over possible jumps of the rate times the product of the two function increments. All jumps change a single occupancy coordinate, hence the integrand is nonnegative. Bounded rates justify differentiation. Let $t\to\infty$ from the empty state. Truncation extends the resulting association to our square-integrable increasing functions.

The upward and downward rates of $W_i$ for jumps of size $1/n$ are $n\lambda S_{i-1}^d$ and $nS_i$. Its first two stationary drift identities yield
$$
 \mu_i=\lambda\mathbb E S_{i-1}^d,\qquad
 C_i:=\operatorname{Cov}(W_i,S_i)
     =\lambda\operatorname{Cov}(W_i,S_{i-1}^d)+\frac{\mu_i}{n}.          \tag{5}
$$
Association gives $C_i\ge v_i$. Since $dx-x^d$ increases on $[0,1]$,
$$
 C_{i+1}\le d\operatorname{Cov}(W_{i+1},S_i)+\frac1n
           =d(C_i-v_i)+\frac1n .                                    \tag{6}
$$
This subtraction retains the variance already accounted for at shorter lengths. Multiplying by $d^{-i-1}$ and summing, using $C_1=\lambda/n$, gives the variance bound in (2). Also $C_i\le C_d d^i/n$. Throughout, positive constants denoted by $C_d$ may change from line to line.

By convexity $\delta_i=\mu_i-q_i\ge0$. Taylor's theorem on $[0,1]$ gives $\delta_{i+1}\le d\delta_i+C_d v_i$, since $q_{i+1}=\lambda q_i^d$. Iterating from $\delta_0=0$ gives the mean bound in (2).

## 2. A tail estimate

Consider the average of $(Q_a-i+1)_+^2$ over servers. For an arrival, the mean excess $(Q_{\rm selected}-i+1)_+$ given the state equals $\sum_{j\ge i}S_j^d$. The extra unit term in the increment of the square occurs when $Q_{\rm selected}\ge i-1$. For services the corresponding terms are $-2W_i$ and $S_i$. Stationarity and (5) therefore give
$$
 \mathbb E W_i=\mu_i+\lambda\mathbb E\sum_{j\ge i} S_j^d
        \le \mu_i+\mathbb E(S_i W_i)
        = \mu_i+\mu_i\mathbb E W_i+C_i .
$$
Here $d\ge2$ and $S_j\le S_i$ for $j\ge i$. Consequently
$$
                    \mathbb E W_i\le(\mu_i+C_i)/(1-\mu_i).            \tag{7}
$$
For $L=\lceil\log_d(A\log s/\epsilon)\rceil$ with fixed $A=4d$ and large $s$, we have $q_L\le s^{-2}$ and $d^L/n=O_d(\log s/s)$. Thus
$$
      \sum_{i\ge L}\mathbb E|S_i-q_i|
           \le 2\mathbb E W_L=O_d(\log s/s).                          \tag{8}
$$

## 3. Absolute errors at short and intermediate lengths

Write $a_i=\mathbb E|S_i-q_i|$, $r_i=\mathbb E(S_i-q_i)^2=v_i+\delta_i^2$, $c_i=\lambda d q_i^{d-1}$, and $b_i=\mu_i-\mu_{i+1}$. These satisfy $a_0=r_0=0$ and
$$
          0\le b_i\le1-q_{i+1}\le C_d\epsilon d^i \qquad(i\ge1).
$$
The drift of $S_i$ equals $\lambda(S_{i-1}^d-S_i^d)-(S_i-S_{i+1})$, and the stationary mean of its total jump rate is $2nb_i$. Apply the stationary drift identity to $\phi_t(S_i-q_i)$ where $\phi_t(x)=\sqrt{x^2+t^2}$. Its derivative has magnitude at most one, $x\phi_t'(x)\ge |x|-t$, and $\phi_t''\le1/t$. Taylor expanding the drift at $q$ leaves a remainder bounded in mean absolute value by $C_d(r_{i-1}+r_i)$, as the drift at $q$ vanishes. Thus
$$
 (1+c_i)a_i\le c_{i-1}a_{i-1}+a_{i+1}
       +C_d(r_{i-1}+r_i+t)+ b_i/(nt).
$$
Taking $t=\sqrt{b_i/n}$ (or a limit when zero), we obtain for $H_i=a_{i+1}-c_i a_i$
$$
 H_i\ge H_{i-1}-e_i,\qquad
 e_i=C_d(r_{i-1}+r_i+\sqrt{b_i/n}),\qquad H_0=a_1\ge0.               \tag{9}
$$

Choose a fixed large $K=K(d)$, and put $m=\lceil\log_d(K/\epsilon)\rceil$. For large $s$ we have $m<L$, $c_i\le1/2$ for all $i\ge m$, and
$$
        q_{m+j}\le \exp(-c\,d^j)\quad(j\ge0)
$$
with $c>0$ depending only on $d,K$. On the other hand
$$
 \prod_{j=i}^{m-1} c_j=d^{m-i}\lambda^{(d^m-d^i)/(d-1)}
                 \ge c' d^{m-i} \quad (1\le i\le m),
$$
since $c_j=d\lambda^{d^j}$ and $-\log\lambda\le2\epsilon$.

For $i<m$, (9) gives $c_i a_i\le a_{i+1}+\sum_{j=1}^i e_j$. Iterating toward $m$ and summing the geometric factors yields
$$
         a_i\le C_d d^i\left(d^{-m}a_m+\sum_{j=1}^m d^{-j}e_j\right).
$$
By (2), $a_m\le\sqrt{v_m}+\delta_m=O_d(s^{-1/2})$. The variance terms in the sum cost $O_d(1/n)$ by (2), and the squared bias terms cost $O_d(d^m/n^2)=O_d(1/(ns))$. The square-root terms sum to $O_d(\sqrt{\epsilon/n})$ by the bound on $b_i$. Hence
$$
          a_i\le C_d\,\epsilon d^i/\sqrt s \qquad (1\le i\le m).       \tag{10}
$$
This has sum $O_d(s^{-1/2})$, and $1-q_i\ge c_d\epsilon d^i$ throughout this range.

## 4. Summing through the upper tail

Now use (9) from the other end. For $m\le i<L$,
$$
     a_{i+1}\le \tfrac12 a_i+a_L+\sum_{j=i+1}^{L-1}e_j ,
$$
since $H_{L-1}\le a_L$. Summing gives
$$
    \sum_{i=m+1}^L a_i
       \le a_m+2(L-m)a_L+2\sum_{j=m+1}^{L-1}(j-m)e_j .             \tag{11}
$$
Here $L-m=O_d(1+\log\log s)$ and $a_L=O_d(\log s/s)$ by (8). Uniformly for $m\le j\le L$ we have $r_j\le C_d\log s/s$ by (2). The weighted sum of these errors in (11) is therefore $O_d(s^{-1/2})$. Finally
$$
                 b_{m+j}\le \mu_{m+j}\le e^{-c d^j}+C_d\log s/s
                      \qquad(0\le j\le L-m).
$$
The weighted sum of square-root terms is $O_d(n^{-1/2})$, since $\sum_{j\ge1} j e^{-c d^j/2}<\infty$ and $(L-m)^2\sqrt{\log s/s}$ is bounded. Equations (8), (10) and (11) prove the first bound of (1). The second follows from (10) on the lower range and from $1-q_i\ge1-q_m\ge c_d>0$ on the upper range.

## 5. Sharpness and necessity

Put $N=nW_1$, the total job count, and $p_k=\Pr(N=k)$, with $p_{-1}=0$. Stationary level crossing gives
$$
     \lambda p_{k-1}=\mathbb E[S_1{\bf1}_{\{N=k\}}]\qquad(k\ge0).
$$
Subtract from $\lambda p_k$ and sum from zero to $k$. It follows that
$$
       \lambda p_k=\mathbb E[(\lambda-S_1){\bf1}_{\{N\le k\}}]
                    \le \mathbb E|\lambda-S_1|.
$$
By (1) the atom bound is $p_k\le C_d\sqrt{s}/n$. Any interval $|W_1-w|\le h/\sqrt{s}$ contains at most $1+2nh/\sqrt{s}$ lattice points. Choosing a fixed sufficiently small $h=h(d)>0$ gives probability at most $1/2$ for all sufficiently large $s$, uniformly in $w$. This proves sharpness by the triangle inequality for the sum of tail differences. If instead $s$ stays bounded along a subsequence, use $\mathbb E|\lambda-S_1|\le2\epsilon$ from $\mu_1=\lambda$. Then $p_k=O(1/n)$ on that subsequence. Intervals about any deterministic $w$ of a sufficiently small fixed radius have probability at most $1/2$ for large $n$. This proves necessity.
