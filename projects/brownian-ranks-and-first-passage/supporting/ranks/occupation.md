# The lower tail of Brownian orthant occupation

**Scope.** We make no priority claim for the fixed-dimensional equivalent (2). [Nakayama (1997)](https://doi.org/10.3792/pjaa.73.26) studies this problem for cones. The [available summary](https://zbmath.org/0884.60073) does not give the precise asymptotic. See [the comparison](PRIOR.md) for the distinction from the uniform estimate.

Let $B_1,\ldots,B_N$ be independent standard Brownian motions from zero. Let
$$
     A_N=\int_0^1\mathbf1_{\{B_i(t)>0\ \forall i\}}\,dt,
     \qquad \beta=\beta_1(N),\qquad r_N=K(1)N^2 2^{-N}.
$$
By [the orthant exponent estimate](../../p10d-orthant-hitting.md), $\beta\sim r_N$ as $N\to\infty$. We prove
$$
 \Pr(A_N\le x)=x^\beta[1+O(N^3 2^{-N})]
                  \qquad(0<x\le1),                                  \tag{1}
$$
uniformly as $N\to\infty$. In particular $r_N\log(1/A_N)$ converges in law to a mean-one exponential. We also obtain for every fixed $N$ a finite strictly positive limit
$$
                 c_N=\lim_{x\downarrow0}x^{-\beta}\Pr(A_N\le x).      \tag{2}
$$
Thus $c_N=1+O(N^3 2^{-N})$ by (1).

This addresses the small-occupation regime in [Humbert and Raschel, p. 3](https://arxiv.org/pdf/2411.17023#page=3). They cite Meyre and Werner (1995), Theorem 2, for upper and lower bounds by fixed positive multiples of $x^\beta$. The full distribution in fixed dimensions is a separate question.

## 1. A weighted transition bound

In the reverse logarithmic clock, $X_i(s)=e^{s/2} B_i(e^{-s})$, $s\ge0$, are independent stationary Ornstein–Uhlenbeck processes with covariance $e^{-|s-t|/2}$. Put $D=(0,\infty)^N$ and $H(s)=\mathbf1_D(X(s))$. Then
$$
               A_N=\int_0^\infty e^{-s}H(s)\,ds .
$$
Write $\mu$ for standard Gaussian measure and $K_t$ for the killed semigroup, imposing avoidance of $D$ throughout $[0,t]$. Boundary conventions agree almost surely by immediate crossings and polarity of simultaneous zeros. By reflection of all coordinates and [the transfer proof](../../p10c-rank-persistence.md#1-a-dimension-free-transfer),
$$
    \|K_t\|_{2\to2}=e^{-\beta t},\qquad
    e^{-\beta(t+4)}\le Q(t):=\langle 1,K_t1\rangle\le e^{-\beta t}.
                                                                         \tag{3}
$$

For $4\le d\le8$ and any deterministic nonnegative bounded measurable weight $w$ with $w(v)\ge e^L$ on $[0,d]$, $L\ge0$, define
$$
 U_w f(y)=\mathbf E_y\left[f(X(d))\exp\left(-\int_0^d w(v)H(v)\,dv\right)\right].
$$
We claim the absolute bound
$$
                \|U_w-K_d\|_{2\to2}\le C N^{1/3}e^{-L/24}.           \tag{4}
$$
Let $Z$ be the exponential path weight minus the hard avoidance indicator. Then $0\le Z\le1$. We first show $\mathbf E_\mu Z\le C N e^{-L/8}$.

Set $a=e^{-L/8}$ and $h=e^{-L/2}$. The probability of a visit to $D$ on $[0,d]$ but none on $[0,d-h]$ is at most $CN\sqrt h$, since some coordinate must hit zero during the last interval. For one coordinate use the representation $e^{-t/2}(X(0)+B(e^t-1))$ with $B$ independent of the starting value, reflection and bounded initial density. On $[0,d-h]$ the probability of visiting $D$ but missing the deeper orthant $(a,\infty)^N$ is at most $C\sqrt N a$. Indeed the events are nested and the difference of their probabilities is bounded by the total variation distance of the path law to its translation by $a$ in each coordinate. Using the stochastic equation $dX=-X\,dt/2+dB$, this translation is obtained by shifting the initial Gaussian and adding drift $a/2$ per Brownian coordinate. The joint relative entropy is $Na^2(1/2+(d-h)/8)$, so Pinsker's inequality suffices.

On reaching the closed deeper orthant by $d-h$, all coordinates stay positive for the next $h$ time units with conditional probability at least $1-CN e^{-c a^2/h}$, by the strong Markov property and reflection in the same representation. On this success the weight is at most $\exp(-he^L)$. These estimates give the claimed bound on $\mathbf E_\mu Z$.

For unit $L^2(\mu)$ functions $f,g$, Hölder gives
$$
 |\langle f,(U_w-K_d)g\rangle|
 \le (\mathbf E_\mu Z)^{1/3}
      \left(\mathbf E_\mu|f(X(0))g(X(d))|^{3/2}\right)^{2/3}.
$$
The expectation on the right is at most one by the free Gaussian hypercontractive inequality $L^{4/3}\to L^4$, since $e^{-d}\le1/9$, applied to $|g|^{3/2}$ and paired with $|f|^{3/2}$. This proves (4).

## 2. Many successive intervals

For $s\ge0$ put
$$
 v_s(y)=\mathbf E_y\exp\left(-\int_0^\infty e^{s-v} H(v)\,dv\right),
 \qquad F(e^s)=\langle1,v_s\rangle=\mathbf E e^{-e^s A_N}.
$$
Whenever $L\ge0$ and $s-L\ge4$, write $U(s,L)$ for the weighted transition on $[0,s-L]$ with weight $e^{s-v}$. By the Markov property $v_s=U(s,L)v_L$. We have
$$
 \|U(s,L)-K_{s-L}\|_{2\to2}
 \le e^{-\beta(s-L)}\big[\exp(C N^{1/3} e^{-L/24})-1\big].            \tag{5}
$$
Partition $[0,s-L]$ into intervals of lengths between four and eight. Factor the ordered product, writing each operator as its killed part plus its difference from that part. By (4) and $\beta\le1/2$ (one positive surviving coordinate suffices in the reflected problem), the norm of the difference on a block ending at $b$ divided by the killed norm is at most $C N^{1/3} e^{-(s-b)/24}$. The sum of these bounds is at most $C' N^{1/3} e^{-L/24}$ by geometric decay. Expanding the product and omitting the all-killed term gives (5). In particular $\|v_s\|_2\le C_N e^{-\beta s}$ for every fixed $N$ by taking $L=0$ for $s\ge4$ and using $v_s\le1$ otherwise.

## 3. The two limits

Put $x=e^{-t}$, $t\ge0$. Avoidance through time $t$ gives $A_N\le e^{-t}$, so (3) gives the lower bound in (1). For $t\le50N+4$, the upper bound follows from probability at most one. Otherwise put $s=t-2N$, $L=48N$. Since on $A_N\le e^{-t}$ the Laplace weight at $e^s$ is at least $\exp(-e^{-2N})$, (5) gives
$$
 \Pr(A_N\le e^{-t})\le e^{e^{-2N}} F(e^s)
 \le \exp\big(e^{-2N}+C N^{1/3} e^{-2N}\big)e^{-\beta(t-50N)} .
$$
Here $\|v_L\|_2\le1$. Since $\beta\sim K(1)N^2 2^{-N}$, this proves (1).

For fixed $N$ let $\Pi$ denote the top eigenprojection of the killed semigroup. Its spectral expansion gives $e^{\beta t}K_t\to\Pi$ in operator norm as $t\to\infty$, by compactness. By (5) and the bound on $\|v_L\|_2$,
$$
 \limsup_{s\to\infty}
 \left| e^{\beta s} F(e^s)- e^{\beta L}\langle 1,\Pi v_L\rangle\right|
 \le C_N\big[\exp(C N^{1/3}e^{-L/24})-1\big].
$$
Let $L\to\infty$. The limit $D_N=\lim_{s\to\infty} e^{\beta s}F(e^s)$ therefore exists and is finite. It is positive by $F(e^s)\ge e^{-1}Q(s)$ and (3). The Laplace–Stieltjes form of Karamata's Tauberian theorem at zero gives (2) with $c_N=D_N/\Gamma(1+\beta)$.

See the [first correction](occupation-sharp.md) and [full profile](../../p10e-occupation-times.md) for a uniform $o(\beta)$ error on the log probability scale. We claim no priority for the fixed-dimensional limit (2) alone. See [the comparison notes](PRIOR.md).
