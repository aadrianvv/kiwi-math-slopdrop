# The stationary short-queue profile and the lattice window in the supermarket model

**Overlap correction.** The with-replacement stationary profile, relative error bound and main consequences were already in this repository’s [R040](../../results/analysis-probability-and-optimization/r040-fixed-choice-supermarket-queues/PROOF.md). This manuscript is retained for comparison and as a self-contained basis for the [companion](FLUCTUATIONS.md); it is not counted as a new solution.

**Research draft.** We address the stationary conjecture following
Theorem 5 in §3 of
[Eschenfeldt and Gamarnik (2016)](https://arxiv.org/pdf/1610.03522)
(see also [ORdős 138](https://ordos-problems.github.io/problems/supermarket-heavy-traffic-stationary-short-queue-profile.html)).
The proof works whenever the **total spare capacity diverges**,
including their $\eta_n=O(\sqrt n)$ regime. We obtain a quantitative
relative estimate for short queues as well as the neighboring
lattice-window profile. The argument is stationary, not an appeal
to relaxation from prescribed initial conditions.

## 1. Statement

Fix an integer $d\ge2$. There are $n$ unbounded FIFO queues with
independent exponential rate-one service at each server. Arrivals
form a Poisson process of rate $n\lambda$, $0<\lambda<1$. Each
arrival samples $d$ queues independently and uniformly, with
replacement, and joins a shortest among them. Ties can be resolved
arbitrarily for the length-count process. Write
$$
 S_i=\frac1n\#\{\text{queues of length at least }i\},\qquad
 S_0=1,\qquad
 v_i=\frac{d^i-1}{d-1},\qquad p_i=\lambda^{v_i}.
$$
All random quantities below are stationary unless time is displayed.
Write $\epsilon=1-\lambda$, $b=n\epsilon$, and consider
$\epsilon\to0$ with $b\to\infty$. All constants are uniform in
these sizes and loads.

**Theorem.** For any fixed $A<\infty$, uniformly for integers $i\ge1$
with $\epsilon d^i\le A$,
$$
  0\le E S_i-p_i\le C_d\,d^{i-1}/n,\qquad
  E|S_i-p_i|\le C_{d,A}\, d^{i-1}\sqrt{\epsilon/n}.         \tag{1}
$$
Equivalently the latter bound relative to the deficit $1-p_i$ is
$O_{d,A}(1/\sqrt b)$ on that range. In particular:

* If $\eta_n\to\infty$ and $\eta_n(1-\lambda_n)\to\beta\in(0,\infty)$,
  then for every $\rho>d$
  $$
      E\sum_{i\ge0}\rho^{-i}
        |\eta_n(1-S_i)-\beta v_i|\longrightarrow0.           \tag{2}
  $$
  This proves convergence in the weighted norm and hence in the
  product topology used for the stationary conjecture. For any
  growing short levels with $\epsilon d^i\to0$ one has
  $(1-S_i)/(\epsilon v_i)\to1$ in $L^1$.
* With $h=\lfloor\log_d(1/\epsilon)\rfloor$, along any subsequence
  with $\epsilon d^h\to u\in[1/d,1]$, for every fixed integer $k$
  $$
      S_{h+k}\ \longrightarrow\
            \exp\{-u d^k/(d-1)\}\quad\text{in }L^1.          \tag{3}
  $$
  In particular the typical queue length and the queue length
  seen by a joining customer are tight after centering by $h$.
  The subsequence qualification accounts for lattice rounding.
  We discuss the distinction from actual elapsed waiting time
  in §5.

The $\rho$ in (2) denotes a weight base, not the traffic intensity.
The conclusion does not include $b=O(1)$; compare the random limit
at the critical $b=1$ in
[Kalimulina, arXiv:2611.22569](https://arxiv.org/pdf/2611.22569).
Related quantitative analyses include Ying (2017) for the unbounded
power-of-two model in a smaller heavy-traffic range and
[Hairi, Liu and Ying](https://arxiv.org/pdf/2012.06613) for
power-of-two systems with finite buffers. These models and regimes
should not be identified with one another.

## 2. Association and a covariance cascade

In the occupancy process the up and down rates for coordinate
$S_i$, in jumps of $1/n$, are
$$
 n\lambda(S_{i-1}^d-S_i^d),\qquad n(S_i-S_{i+1}).
 \tag{4}
$$
These rates are bounded in total by $2n$. The stationary law
exists and has all moments of the total population. Indeed for
queue lengths $q_j$ take $V=\sum_j a^{q_j}$, $1<a<1/\lambda$.
The chosen minimum has no larger expected $a$-power than the
first sampled length, so
$$
 \mathcal L V\le
   [\lambda(a-1)+a^{-1}-1]V+(1-a^{-1})n.
$$
The coefficient is negative. The usual countable-state drift
criterion gives positive recurrence and stationary integrability
of $V$; the occupancy chain is irreducible, since all queues can
empty and sampling only a specified server has positive probability.
For fixed $n$ this also gives the indicated moments by bounding the
maximum length. Thus the unbounded stationary drift identities
below are justified, or one may first truncate.

We will use positive association: any two integrable increasing
functions used below have nonnegative covariance. Here is a
semigroup proof. The rates (4) give an order-preserving coupling
of two ordered states: at each coordinate and direction make
jumps simultaneously at the common rate, and use the excess
for the corresponding state alone. When coordinates coincide,
the larger state has at least the up rate and at most the down
rate there. Where they differ, a single extra step cannot
cross the gap. Hence the semigroup $P_t$ preserves increasing
functions. For bounded increasing $f,g$,
$$
 P_t(fg)-P_t f\,P_t g
    =\int_0^t P_{t-s}\Gamma(P_s f,P_s g)\,ds,
$$
where $\Gamma(f,g)(x)$ is the sum over jumps $x\to y$ of the rate
times $(f(y)-f(x))(g(y)-g(x))$. This follows by differentiating
$P_{t-s}[(P_s f)(P_s g)]$; the generator is bounded on bounded
functions. Each jump changes only one coordinate, so every term
is nonnegative. Start at zero and pass to stationarity, then use
truncation for the unbounded nonnegative functions in the proof.

Put
$$
 T_i=\sum_{j\ge i}S_j,\quad \mu_i=E S_i,\quad
 C_i=\operatorname{Cov}(T_i,S_i),\quad V_i=\operatorname{Var}(S_i),
 \qquad D=\lambda d.
$$
Here $T_i$ is excess workload in customer counts per server,
not the scaled deficit of the cited paper. All of $C_i,V_i$ are
nonnegative, and $C_i\ge V_i$ by association. The up and down
rates of $T_i$ are $n\lambda S_{i-1}^d$ and $n S_i$, respectively.
Stationarity of $T_i$ and $T_i^2$ gives
$$
    \mu_i=\lambda E S_{i-1}^d,\qquad
    C_i=\lambda\operatorname{Cov}(T_i,S_{i-1}^d)+\mu_i/n.
 \tag{5}
$$
In particular $\mu_1=\lambda$ and $C_1=\lambda/n$.

Since $d x-x^d$ increases on $[0,1]$, association and
$T_{i+1}=T_i-S_i$ give the crucial subtraction
$$
       C_{i+1}\le D(C_i-V_i)+\mu_{i+1}/n.
$$
In heavy traffic $D$ stays bounded away from one on the high
side. Divide by $D^i$ and telescope, retaining $-V_i$:
$$
 \boxed{
     \sum_{i\ge1}\frac{V_i}{D^{i-1}}\le
       \frac1n\sum_{i\ge1}\frac{\mu_i}{D^{i-1}}\le C_d/n,
     \qquad C_i\le C_d D^{i-1}/n .}                         \tag{6}
$$
The second bound follows from the same finite telescoping.

As $p_{i+1}=\lambda p_i^d$, (5) and Jensen give $\mu_i\ge p_i$.
By Taylor's inequality on $[0,1]$,
$$
      0\le\mu_{i+1}-p_{i+1}
        \le D(\mu_i-p_i)+C_d V_i.
$$
Iterating from $\mu_1=p_1$ and using (6) gives
$$
          0\le\mu_i-p_i\le C_d D^{i-1}/n                  \tag{7}
$$
at **every** level. Also $1-\mu_i\le1-p_i\le\epsilon v_i$.
At the center, (6) already gives the desired concentration.
At fixed small $i$, however, its variance bound alone is not
enough on the much smaller deficit scale.

## 3. A stopped semigroup for the short levels

Center at the exact deterministic profile. Write
$$
   x_i=S_i-p_i,\qquad
   a_i=\lambda d p_i^{d-1},\qquad
   R_i=\lambda(S_i^d-p_i^d)-a_i x_i .
$$
Then $x_0=R_0=0$, $0\le R_i\le C_d x_i^2$, and by (4)
$$
 dx_i=\big[a_{i-1}x_{i-1}-(1+a_i)x_i+x_{i+1}
               +R_{i-1}-R_i\big]\,dt+dM_i .              \tag{8}
$$
The $M_i$ are orthogonal compensated jump martingales since a
jump changes just one coordinate. Their expected bracket rates
in stationarity are $2(\mu_i-\mu_{i+1})/n$, by balancing the
two rates in (4).

Choose a sufficiently small fixed $\alpha>0$ depending only on
$d$, and set
$m=\lfloor\log_d(\alpha/\epsilon)\rfloor$. For large $n$,
$m\ge2$, $d^m\asymp_d1/\epsilon$, and all $a_i$ for $i\le m$
are at least $1+\kappa$ for some fixed $\kappa>0$. Indeed
$p_i\ge1-\alpha/(d-1)$ there and $\lambda\to1$.
Normalize by
$$
       w_1=1,\qquad w_{i+1}=1+a_i w_i .
$$
For $1\le i\le m$,
$$
       c_d d^{i-1}\le w_i\le C_d d^{i-1},
       \qquad D^{i-1}\asymp_d d^{i-1}.                    \tag{9}
$$
For the first lower bound use
$\prod_{j=1}^{i-1}a_j=d^{i-1}p_i/p_1$; the upper follows from
$a_i\le d$. The second comparison follows since
$\epsilon m\to0$.

For $1\le i<m$ set $U_i=x_i/w_i$, with $U_m=x_m/w_m$ a
time-dependent boundary. The linear part of the drift of $U$
is a birth-death generator with down and up rates
$$
       l_i=1-1/w_i,\qquad r_i=w_{i+1}/w_i=a_i+1/w_i.
$$
In particular $l_1=0$, $l_i+r_i=1+a_i$, and
$r_i-l_i\ge\kappa$. Kill this auxiliary continuous-time chain
upon hitting $m$. Denote its substochastic semigroup on
$1,\ldots,m-1$ by $P_t(i,j)$. Uniformly in $i,j,m$,
$$
 \int_0^\infty P_t(i,j)\,dt\le C_d,\qquad
 \int_0^\infty r_{m-1}P_t(i,m-1)\,dt=1 .                 \tag{10}
$$
Indeed the embedded chain jumps up with probability at least
$p_+>1/2$ independent of $m$. After a jump up from $j$, the
probability of returning before absorption is at most
$(1-p_+)/p_+$ by comparison with the biased walk on the line
(or the exponential supermartingale). Thus each visit has
uniformly positive escape probability, and holding times have
bounded mean. Absorption is certain, and its probability flux
is the integrand in the second identity.

Apply variation of constants to the finite system (8) divided by
the weights, on $[0,t]$ from a stationary start. The $i$th
coordinate at time $t$ is the sum of the following four terms:
$$
 \begin{split}
 &\sum_{j<m}P_t(i,j)U_j(0),\\
 &\int_0^t P_{t-s}(i,m-1)r_{m-1}U_m(s)\,ds,\\
 &\int_0^t\sum_{1\le j<m}P_{t-s}(i,j)
               \frac{R_{j-1}(s)-R_j(s)}{w_j}\,ds,\\
 &\sum_{1\le j<m}\int_0^t\frac{P_{t-s}(i,j)}{w_j}\,dM_j(s).
 \end{split}
$$
In the first sum indices likewise start at 1. For fixed $n$
the first term tends to zero in $L^1$ by absorption.
The second has expected magnitude at most
$$
       E|U_m|\le
       \frac{\sqrt{V_m}+\mu_m-p_m}{w_m}
       \le C_d\big(\sqrt{\epsilon/n}+1/n\big)
$$
by (6), (7), (9) and (10).

The third has expected magnitude bounded by
$$
 C_d\sum_{j<m}\frac{V_j+(\mu_j-p_j)^2}{D^{j-1}}
    \le C_d\left(\frac1n+\frac{D^m}{n^2}\right)=O_d(1/n).
$$
Here and below the sum starts at 1. We used (10), (9), the
bound on $R_j$, and (6)–(7). In particular the full variance
sum in (6) is used, so there is **no factor $m$ multiplying
$1/n$**.

By the martingale isometry the fourth term has second moment
at most
$$
  \sum_{j<m}\frac{2(\mu_j-\mu_{j+1})}{n w_j^2}
       \int_0^\infty P_s(i,j)^2\,ds
  \le \frac{C_d\epsilon}{n}\sum_{j\ge1}d^{-j}
  \le C'_d\epsilon/n.
$$
Indeed $P_s^2$ here denotes the square of a scalar entry,
bounded above by that entry, and
$\mu_j-\mu_{j+1}\le1-\mu_{j+1}\le\epsilon v_{j+1}$.

Letting $t$ go to infinity at fixed $n$ and using stationarity
now gives $E|U_i|\le C_d\sqrt{\epsilon/n}$ uniformly for
$i<m$, since $n\epsilon\to\infty$. Multiplying by $w_i$ proves
(1) for the short levels. For $i\ge m$ with $\epsilon d^i\le A$,
(6) and (7) directly bound $E|x_i|$ by
$C_d(\sqrt{d^{i-1}/n}+d^{i-1}/n)$, which suffices since
$\epsilon d^i$ is bounded below there. This proves (1).

## 4. Convergence and tail mass

On the range in (1), $1-p_i\asymp_{d,A}\epsilon d^{i-1}$ by
$1-e^{-\epsilon v_i}\le 1-p_i\le\epsilon v_i$.
When $\epsilon d^i\to0$, the latter upper and lower bounds
are asymptotic. This proves the short-level assertions. For
(2), each fixed coordinate converges in $L^1$, and the expected
absolute discrepancy is bounded by
$(\eta_n\epsilon+\beta)v_i$, summable with the stated weights.
The logarithmic-window limit (3) follows by expanding
$\log\lambda=-\epsilon+O(\epsilon^2)$.

Here is a useful bound beyond the window. Nonnegative summation,
(5), monotonicity in the **level** and (6) yield
$$
 E T_{j+1}=\lambda\sum_{i\ge j} E S_i^d
        \le\lambda E(S_j T_j)
        =\lambda(\mu_j E T_j+C_j),\qquad
 E T_j\le\frac{\mu_j+\lambda C_j}{1-\lambda\mu_j}.          \tag{11}
$$
At $j=h+k$ for fixed positive $k$, $C_j=O_{d,k}(1/b)$ and
$\mu_j\le\exp(-c_d d^k)+o(1)$, uniformly in the lattice phase.
Thus the upper tail of the centered empirical law vanishes
even in expected first moment as $n$ then $k$ tend to infinity.
For the lower tail sum $1-\mu_i\le\epsilon v_i$ over
$i\le h-k$, giving $O_d(d^{-k})$.
In particular the centered empirical measures converge in
expected first Wasserstein distance along the subsequences
in (3), since on the integers this distance is the sum of
absolute tail differences. This concerns a typical queue and
the empirical distribution, **not** the maximum of all $n$ queues.

## 5. A stationary arrival

By PASTA, conditional on the prearrival occupancy, the probability
that the chosen queue has at least $i$ customers is $S_i^d$.
Hence its centered length $J-h$ is tight, with tail limit
$\exp\{-u d^{k+1}/(d-1)\}$ at integer $k$ on the subsequences of
(3). This also describes the conditional mean time until service
given the observed length.

There is a distinction if “delay” means elapsed time rather than
the queue length or its conditional time equivalent. Conditional
on $J$ customers ahead, the actual FIFO waiting time $W$ is a
sum of $J$ independent unit-rate exponentials by memorylessness.
Consequently
$$
                  (W-h)/\sqrt h\ \Rightarrow\ N(0,1).
$$
This follows from $J=h+O_{\mathbb P}(1)$ and the ordinary
central limit theorem, or by conditioning on $J$. Adding one's
own service time makes no difference on this scale. Thus
upper and lower windows $h\pm\omega_n$ for **queue counts**
hold for every $\omega_n\to\infty$; for elapsed times one cannot
assert that for $\omega_n=o(\sqrt h)$.

