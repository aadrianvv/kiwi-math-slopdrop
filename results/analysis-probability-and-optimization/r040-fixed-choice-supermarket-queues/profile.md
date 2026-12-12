# The stationary profile and its slow Gaussian evolution

Use the notation of the [profile estimates](PROOF.md) and [Gaussian fluctuation theorem](CLT.md). Let the stationary queue process run in its original time units. Suppose $\epsilon=1-\lambda\downarrow0$, $s=n\epsilon\to\infty$ and
$$
 h=\lfloor\log_d(1/\epsilon)\rfloor,\quad
 \{\log_d(1/\epsilon)\}\to\theta,\quad
 x_j=d^{j-\theta}/(d-1),\quad w_j=x_j e^{-x_j},\quad
 \gamma=\sum_{j\in\mathbb Z}w_j,\quad \pi_j=w_j/\gamma .
$$
For $i\ge1$ put $X_i(t)=S_i(t)-q_i$, extending by zero for $i\le0$. Write
$$
 U^n_j(t)=\sqrt{s}\,X_{h+j}(t),\quad j\in\mathbb Z,\qquad
 Z^n(t)=\sum_j U^n_j(t).
$$

**Theorem.** For every fixed $T<\infty$, on $[0,T]$,
$$
       U^n(\cdot)\ \Rightarrow\ \pi G
              \quad\text{in }D([0,T],\ell^1(\mathbb Z)),              \tag{13}
$$
where $G\sim N(0,\gamma)$ and the limit is constant in time. On the longer time scale,
$$
 \big(Z^n(\cdot/\epsilon),U^n(\cdot/\epsilon)\big)
      \ \Rightarrow\ (Z,\pi Z)
      \quad\text{in }D([0,T],\mathbb R)\times L^1([0,T],\ell^1(\mathbb Z)),
                                                                         \tag{14}
$$
where $Z$ is the stationary Ornstein–Uhlenbeck process
$$
       dZ_t=-\gamma^{-1} Z_t\,dt+\sqrt{2}\,dB_t .
$$
The spaces $D$ have the usual Skorokhod $J_1$ topology. Joint convergence at any finite list of times also holds in (14).

## 1. The profile on bounded intervals

The estimates (10) of the profile proof and §3 of the Gaussian proof imply
$$
        \lim_{J\to\infty}\limsup_n
             \mathbb E\sum_{|j|>J}|U^n_j(0)|=0,                       \tag{15}
$$
since $m-h$ stays bounded. By (2), any fixed set of shifted coordinates has uniformly bounded second moments. Hence the laws are tight in $\ell^1$ and the norms are uniformly integrable. Indeed finite-coordinate projections approximate the vectors in mean norm by (15).

The drift of $U^n$ is its linearization plus an error. For $i=h+j\ge1$ the linearization is
$$
 (A_n u)_j=c_{i-1}u_{j-1}-(1+c_i)u_j+u_{j+1},\qquad c_i=d\lambda^{d^i},
$$
where the input coordinates with $h+j\le0$ are set to zero, as are the corresponding output coordinates. The operators are uniformly bounded on $\ell^1$. They converge strongly, by inspection on finitely supported sequences, to
$$
          (Au)_j=p_{j-1}u_{j-1}-(1+p_j)u_j+u_{j+1},
              \qquad p_j=d e^{-d^{j-\theta}} .
$$
The expected norm of the drift error is at most $C_d\sqrt{s}\sum_{i\ge1}r_i=o(1)$ by Taylor expansion. Indeed (2) gives $\sum_{i\le L}r_i=O_d(\log s/s)$ by geometric summation and (8) bounds the rest since $r_i\le a_i$.

The compensated martingale for coordinate $i$ on the scaled amplitude has expected squared terminal value $2T\epsilon b_i$ by stationarity. Up to level $L$ we have $\sum_{i\le L}\sqrt{b_i}=O_d(1)$ by the bounds on $b_i$ in §§3–4 of the profile proof. Thus Doob's inequality bounds the expected sum of the suprema through $L$ by $O_T(\sqrt{\epsilon})$. Above $L$ use total variation of the jumps and their compensators, with expected sum at most $4T\sqrt{s}\,\mu_{L+1}=o(1)$ by (8). All these bounds concern a fixed time interval.

Gronwall's inequality now yields
$$
        \sup_{0\le t\le T}\|U^n(t)-e^{tA_n}U^n(0)\|_1\to0
                  \quad\text{in probability}.
$$
By the power series and uniform operator bound, $e^{tA_n}\to e^{tA}$ strongly, uniformly on bounded time intervals and on compact sets of input vectors. Along any subsequence with $U^n(0)\Rightarrow U$, stationarity therefore gives $e^{tA}U\stackrel{\rm law}=U$ for every $t$.

The operator $A$ is the forward generator of a birth-and-death chain on $\mathbb Z$ with right rates $p_j$ and left rates one. It has detailed balance $\pi_j p_j=\pi_{j+1}$. The rates are bounded, the chain is irreducible, and $\pi$ is a probability law. Thus its transition laws converge in total variation to $\pi$ from every starting state, for instance by uniformization with rate $d+2$ and the countable-state ergodic theorem. Consequently $e^{tA}u\to\pi\sum_j u_j$ in $\ell^1$ for each signed $u\in\ell^1$ by summation. The invariance in law forces $U=\pi\sum_j U_j$ almost surely. The sum has the limiting law of $Z^n(0)$ by continuity, proving (13) by the scalar Gaussian theorem. In particular uniform integrability gives
$$
            \mathbb E\|U^n(0)-\pi Z^n(0)\|_1\to0 .                    \tag{16}
$$

## 2. Integrating out the short coordinates

We show, uniformly for $0\le t\le T$ in probability, that
$$
     \int_0^t Z^n(u/\epsilon)\,du
       -\gamma\sqrt{s}\int_0^{t/\epsilon}X_1(v)\,dv\ \longrightarrow\ 0 .
                                                                         \tag{17}
$$
This step needs control on a longer interval than §1. Define
$$
   I_i(t)=\sqrt{s}\int_0^{t/\epsilon}X_i(v)\,dv,\qquad
   P_i=\sum_{j=1}^i X_j.
$$
Write $M_i$ for the martingale part of $P_i$ starting at zero, and $D_i=\lambda(S_i^d-q_i^d)-c_i X_i$, so $|D_i|\le C_d X_i^2$. The drift of $P_i$ is $-X_1+X_{i+1}-c_i X_i-D_i$. Thus
$$
 \begin{split}
     I_{i+1}(t)&=c_i I_i(t)+I_1(t)+E_i(t),\\
     E_i(t)&=\sqrt{s}\left[P_i(t/\epsilon)-P_i(0)-M_i(t/\epsilon)
                             +\int_0^{t/\epsilon}D_i(v)\,dv\right].
 \end{split}
$$
For each fixed integer $J\ge0$, let $k=m+J$. We claim
$$
                \mathbb E\sum_{i<k,\ i\ge1}d^{-i}\|E_i\|_\infty=o(1),    \tag{18}
$$
where the supremum is over $[0,T]$.

* The integral terms contribute at most $C_d T(\sqrt{s}/\epsilon)\sum_{i<L}d^{-i}r_i=O_{d,T}(s^{-1/2})$ by (2), since $k<L$ eventually.
* The bracket of $M_i$ has stationary mean rate $2(\mu_1-\mu_{i+1})/n$, as its jumps occur on the first $i$ levels. Hence $\sqrt{s}\,\mathbb E\sup_{v\le T/\epsilon}|M_i(v)|\le C_T\sqrt{\mu_1-\mu_{i+1}}$. This is bounded and tends to zero for fixed $i$. Sum with the geometric weights.
* For the endpoints, a unit interval bound is
$$
  n\,\mathbb E\sup_{0\le v\le1}|X_i(v)|^2
       \le C_d\left[n(r_{i-1}+r_i+r_{i+1})+b_i\right].
$$
Indeed use the drift bound $d|X_{i-1}|+(d+1)|X_i|+|X_{i+1}|$, stationarity, Cauchy–Schwarz and Doob's inequality for the coordinate martingale. The right side is $O_d(d^i)$ through $k$ for large $n$, by (2) and $d^{k+1}/n\to0$. For fixed $i$ it tends to zero by §1 of the Gaussian proof. Cover $[0,T/\epsilon]$ by $\lceil T/\epsilon\rceil$ unit intervals and bound the squared maximum by the sum of their squared maxima. Since $s=n\epsilon$, this gives
$$
   \sqrt{s}\,\mathbb E\sup_{v\le T/\epsilon}|X_i(v)|\le C_{d,T}d^{i/2}
$$
through $k$, with convergence to zero for each fixed $i$. Summing first over $j\le i$ for $P_i$, then with weights $d^{-i}$, gives the endpoint estimate.

This proves (18). Let $f_1=1$, $f_{i+1}=c_i f_i+1$. Iterating the recursion for $I_i$ and using $c_i\le d$ gives
$$
 \mathbb E\left\|\epsilon\sum_{i=1}^{k}I_i
          -\left(\epsilon\sum_{i=1}^{k} f_i\right)I_1\right\|_\infty
        \le C_d\epsilon d^k\mathbb E\sum_{i=1}^{k-1} d^{-i}\|E_i\|_\infty
        =o(1).
$$
For fixed $J$ the same comparison with $q'_i=t_i q_i/\lambda$ shows
$$
        \epsilon\sum_{i=1}^{k}|f_i-q'_i|
        \le C_d\epsilon d^k\sum_{i\ge1}d^{-i}(1-q_i^d)=o(1)
$$
by dominated convergence. Here $q'_1=1$ and $q'_{i+1}=c_i q'_i+q_i^d$. Taking $J=0$, the coefficient $\epsilon\sum_{i\le m} f_i$ is bounded below away from zero by the single derivative term $\epsilon q'_m$. The expected supremum of $\epsilon\sum_{i\le m}I_i$ is bounded by $T\sqrt{s}\sum_i a_i=O_T(1)$. Thus $\mathbb E\|I_1\|_\infty$ stays bounded.

Finally the expected supremum of $\epsilon\sum_{i>m+J}I_i$ is at most $T\sqrt{s}\sum_{i>m+J}a_i$, vanishing in the iterated limit by (15). Also $\epsilon\sum_{i>m+J}q'_i$ vanishes in the same limit and $\epsilon\sum_{i\ge1}q'_i\to\gamma$. Taking first $n\to\infty$ and then $J\to\infty$ proves (17), even in expected supremum norm.

## 3. Brownian driving noise

Set $\widehat Z^n(t)=Z^n(t/\epsilon)$. Its martingale decomposition is
$$
  \widehat Z^n(t)=Z^n(0)+N^n(t)-I_1(t),\qquad
  \langle N^n\rangle_t=\int_0^t(\lambda+S_1(u/\epsilon))du .
$$
The bracket converges uniformly on bounded intervals in mean to $2t$ by stationarity and $\mu_1=\lambda$. The jumps have magnitude $\sqrt{s}/n\to0$. The martingale functional central limit theorem yields $N^n\Rightarrow\sqrt2 B$ jointly with the initial value, with $B$ independent of the limiting initial Gaussian. For the independence assertion one may condition by any bounded nonnegative continuous weight on the initial value with positive limiting expectation. The martingale and bracket identities still hold, and bracket convergence and the jump bound persist, giving the same Brownian limit under this change of law.

By (17), $I_1$ can be replaced by $\gamma^{-1}\int_0^\cdot\widehat Z^n(u)\,du$ with uniformly negligible error in probability. The resulting linear integral equation is continuous at continuous driving paths by Gronwall's inequality. This gives the stated stationary Ornstein–Uhlenbeck limit. Stationarity and (16) give convergence to zero in mean of
$$
             \int_0^T\|U^n(t/\epsilon)-\pi\widehat Z^n(t)\|_1\,dt ,
$$
as well as convergence to zero of the difference at any finite list of times. This proves (14).
