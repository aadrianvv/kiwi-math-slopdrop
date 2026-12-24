# Fluctuations, the slow diffusion, and the first correction in the supermarket model

**Overlap correction.** R040 already gives the [scalar Gaussian limit](../../results/analysis-probability-and-optimization/r040-fixed-choice-supermarket-queues/CLT.md), the [rank-one profile and slow Ornstein–Uhlenbeck limit](../../results/analysis-probability-and-optimization/r040-fixed-choice-supermarket-queues/profile.md) with replacement. This draft overlaps those results. Its proposed extensions are moment convergence for the profile, an explicit first-order lattice-periodic bias, and the extension to sampling without replacement.

**Research draft; companion to [the stationary profile proof](PROOF.md).**
Use the model and all the notation of that proof. In particular
$\epsilon=1-\lambda\to0$, $b=n\epsilon\to\infty$,
$h=\lfloor\log_d(1/\epsilon)\rfloor$, $d\ge2$ fixed. The process
starts in stationarity. The main proof uses sampling with replacement;
§8 gives the changes for sampling without replacement.

Pass to any subsequence with $\epsilon d^h\to u\in[1/d,1]$.
For $k\in\mathbb Z$ put
$$
 t_k=\frac{u d^k}{d-1},\qquad P_k=e^{-t_k},\qquad
 \gamma_k=t_k P_k,\quad G_k=\sum_{l\ge k}\gamma_l,\quad
 G=\sum_{k\in\mathbb Z}\gamma_k.
$$
Write
$$
 x_i=S_i-p_i,\quad H_i=\sqrt b\,x_i,\qquad
 Y^{(n)}_k=H_{h+k},\qquad Z_n=\sum_{i\ge1}H_i
$$
with $H_i=0$ for $i\le0$. Thus $Z_n$ is the scaled error of
the empirical mean queue length relative to the exact mean-field
center $\sum_{i\ge1}p_i$.

**Theorem.**

1. In $\ell^1(\mathbb Z)$, at a stationary observation,
   $$
       Y^{(n)}\ \Rightarrow\ (\gamma_k Z/G)_{k\in\mathbb Z},
       \qquad Z\sim N(0,G).                                      \tag{F1}
   $$
   Moreover $E\|Y^{(n)}\|_1\to\sqrt{2G/\pi}$ and
   $E\|Y^{(n)}\|_2^2\to\sum_k\gamma_k^2/G$; the individual second
   moments converge as well.
2. The process $Z_n(t/\epsilon)$ converges in $D([0,T])$,
   for each finite $T$, to the stationary Ornstein–Uhlenbeck process
   $$
                     dZ=-Z\,dt/G+\sqrt 2\,dB .                    \tag{F2}
   $$
   In particular (F1) holds jointly at finitely many of these
   accelerated times with the corresponding values of this process.
3. As deterministic vectors in $\ell^1(\mathbb Z)$, taking components
   at original levels $i\le0$ to be zero,
   $$
       \big(b(\mu_{h+k}-p_{h+k})\big)_k
            \ \longrightarrow\ \left(\frac{t_k^2 e^{-t_k}}{2G}\right)_k.
                                                                    \tag{F3}
   $$
   In particular
   $$
      E T_1-\sum_{i\ge1}p_i=\frac{1}{b}\left(
        \frac{\sum_k t_k^2 e^{-t_k}}{2\sum_k t_k e^{-t_k}}+o(1)\right).
                                                                    \tag{F4}
   $$
   The coefficient in (F4) is a nonconstant multiplicatively
   periodic function of the lattice phase, with logarithmic average
   $1/2$.

At fixed load, see [Graham (2005)](https://arxiv.org/abs/math/0312334)
for a stationary functional CLT in the shortest-of-several model.
At order-one **total** spare capacity, compare the non-Gaussian
stationary mixture, slow diffusion and corrected balance arguments
in [Kalimulina (2026)](https://arxiv.org/abs/2611.22569).
The regime, normalizations, and conclusions here are different.
For $d=2$ the first term beyond mean field in
[Gast's numerical prediction, §3.4.5, eq. (3.18)](https://polaris.imag.fr/nicolas.gast/pdfs/hdr_gast.pdf#page=36)
is approximately $\lambda^2/(2n(1-\lambda))$. Formula (F4)
gives a joint heavy-traffic first correction, including the lattice
effect; we do not assert a second correction, nor read a numerical
approximation as an exact identity.

## 1. Preliminary bounds

Equation numbers without an F are those of the companion proof.
By its association argument, the exact covariance recursion (5),
and bounds (6), (7), (11), writing $D=d\lambda$,
$$
 \begin{split}
 &C_i=\operatorname{Cov}(T_i,S_i)\ge V_i=\operatorname{Var}(S_i),
 \quad C_i\le C D^{i-1}/n,\quad \sum_{i\ge1} V_i/D^{i-1}\le C/n,\\
 &0\le \mu_i-p_i\le C D^{i-1}/n,\qquad
 E T_i\le(\mu_i+\lambda C_i)/(1-\lambda\mu_i).
 \end{split}                                                     \tag{F5}
$$
Here and below $C$ may depend on $d$, and dependence on fixed
window offsets is allowed when indicated. For $i\le h+J$ with
fixed $J$, $D^{i-1}\asymp d^{i-1}$ and hence
$$
 \|H_i\|_{L^2}\le C_J\sqrt{\epsilon d^i},\qquad
 \sum_{i\le h+J} E x_i^2/D^{i-1}\le C_J/n.                         \tag{F6}
$$
In the second inequality the squared biases contribute only
$O_J(D^h/n^2)$. Thus the left tails of the vectors in (F1)
are negligible in expected $\ell^1$ norm and expected squared
$\ell^2$ norm. The right tails require more work.

## 2. A right-tail estimate

Take a fixed $r\in(0,1)$ with $\kappa=d r^{d-1}<1$, then a
fixed positive $J$ so large that $m=h+J$ satisfies
$p_m,\mu_m<r/4$ for all large $n$, by (3) and (F5).
In particular $E T_m=O_J(1)$ and $C_m=O_J(1/b)$. Write
$$
 L_n=E[T_m\,{\bf1}_{S_m>r}].
$$
We have $L_n=O_J(1/b)$: bound the indicator by
$(2/r)(S_m-r/2)_+$, note that the covariance of $T_m$ with
this positive part is at most $C_m$ by association applied to
$\min(S_m,r/2)$, and use $E(S_m-r/2)_+\le C_r V_m$.
In §5 we will improve this to $o(1/b)$.

We claim that for some $\theta>0$ and all integral $l\ge0$,
$$
 \begin{split}
 E\sum_{k>l}|x_{m+k}|
 &\le C_J\left(e^{-\theta l}\|x_m\|_{L^2}
                   +n^{-1/2}+L_n+b^{-2}\right),\\
 E\sum_{k>l} x_{m+k}^2
 &\le C_J\left(e^{-2\theta l} E x_m^2+n^{-1}+L_n+b^{-2}\right).
 \end{split}                                                     \tag{F7}
$$
All constants here are independent of $l$. The key is to
transport the **differences** of the nonlinear excesses, not
to pay separately for each of their two endpoints.

Indeed set
$$
 f(s)=\lambda\min(s,r)^d,\qquad
 e_i=\lambda S_i^d-f(S_i),\qquad
 q_i=\frac{f(S_i)-f(p_i)}{S_i-p_i},\quad i\ge m,
$$
using any value in $[0,\kappa]$ for a vanishing denominator.
Thus $0\le q_i\le\kappa$, $e_i$ decreases with the level, and
$\sum_{i\ge m}E e_i\le L_n$. From
$\mu_{i+1}\le\kappa\mu_i+E e_i$ we have, for $K\ge0$,
$$
       \sum_{k\ge K}\mu_{m+k}\le C(\kappa^K+L_n).                   \tag{F8}
$$
For $i>m$ subtract
$N_i(t)=\int_0^t e^{-(t-s)}\,dM_i(s)$ from $x_i(t)$,
where $M_i$ are the martingales of (8); set $N_m=0$.
With $\Delta_i=\mu_i-\mu_{i+1}$, uniformly for $t\ge0$,
$$
            \|N_i(t)\|_{L^2}\le\sqrt{\Delta_i/n},
            \qquad E|N_i(t)|\le4\Delta_i.                         \tag{F9}
$$
The first bound is the isometry with expected bracket rate
$2\Delta_i/n$. For the second, the expected total variation
rate of the jumps of $S_i$ is $2\Delta_i$, and the compensator
contributes at most the same again.

By (4), or directly by substituting in (8), $U_i=x_i-N_i$
on $i>m$ satisfies the following pathwise linear equation in
columns indexed by $k=i-m\ge1$. Its homogeneous part moves mass
from $k$ to $k+1$ at rate $q_{m+k}(t)$ and from $k$ to $k-1$ at
rate one, killing at zero. Its forcing consists of

* $q_m x_m$ at site 1;
* $e_{i-1}-e_i$ at site $k$;
* $q_{i-1}N_{i-1}-q_i N_i+N_{i+1}$ at site $k$.

The coefficients can depend on the entire driving path: we use
the propagator only for ordinary time integrals **after** the
subtraction, not as an anticipating stochastic integrand.
For fixed $n$ the paths on bounded intervals have finitely many
jumps and finite support in the random occupancies, while the
deterministic tail is summable. Alternatively the time-dependent
homogeneous operators are bounded on $\ell^1$.

For a column starting at site $k$, after elapsed time $v$ the
total surviving mass is bounded by
$$
             g_k(v)=\min(1,e^{\theta k-av}),\qquad
             \int_0^\infty g_k(v)\,dv\le C(1+k),
$$
and the mass at sites $>l$ by $e^{\theta(k-l)-av}$.
These bounds hold for each realized propagator: freeze the
coefficient functions and compare with the walk on $\mathbb Z$
of constant up rate $\kappa$, down rate one, before killing,
by thinning up jumps. The exponential moment of this walk gives
$a=1-e^{-\theta}-\kappa(e^\theta-1)>0$ for small $\theta>0$.

Apply variation of constants on $[0,t]$ and use positivity to
bound magnitudes. The initial term tends to zero in expected
$\ell^1$ as $t\to\infty$ at fixed $n$, by dominated convergence
using $g_k(t)$ and $E T_m<\infty$. The contribution from site 1
beyond $l$ has $\ell^1$ norm with $L^2$ norm bounded by
$C e^{-\theta l}\|x_m\|_{L^2}$, by the deterministic exponential
bound and Minkowski. The expected $\ell^1$ cost of the second
forcing is at most
$$
 C\sum_{k\ge1} k E(e_{m+k-1}-e_{m+k})\le C L_n,
$$
by summation by parts.

For the last forcing group each $N_{m+k}$ with its at most three
affected sites and also include the direct $N_{m+k}(t)$ in
$x=U+N$. Split at
$K_0=\lceil4\log(2+b)/|\log\kappa|\rceil$.
The near part has $\ell^1$ norm with $L^2$ norm at most
$$
 C\sum_{k=1}^{K_0}(1+k)\sqrt{\Delta_{m+k}/n}
       \le C_J/\sqrt n,
$$
by (F9), the integrated $g_k$ bound, and (F8), since
$\Delta_{m+k}\le C(\kappa^k+L_n)$ and
$(1+K_0)^2\sqrt{L_n}=O_J(1)$. The far part costs in expected
$\ell^1$ norm at most
$$
 C\sum_{k>K_0}(1+k)\Delta_{m+k}
 \le C\sum_{k\ge\lfloor K_0/2\rfloor}\mu_{m+k}
 \le C(\kappa^{\lfloor K_0/2\rfloor}+L_n).
$$
The middle inequality telescopes and uses level monotonicity
to absorb the endpoint term $K_0\mu_{m+K_0+1}$.

For clarity, if $|x_i|\le A_i+B_i$ with both terms nonnegative
and $|x_i|\le1$, then $x_i^2\le2A_i^2+2B_i$.
Use $A$ for the boundary and near terms controlled in $L^2$
and $B$ for the others, and use $\sum A_i^2\le(\sum A_i)^2$.
Taking $t\to\infty$ by stationarity proves both bounds (F7).

In particular $E\sum_i x_i^2=O(1/b)$, and
$$
       \lim_{K\to\infty}\limsup_n E\sum_{|k|>K}|Y^{(n)}_k|=0.     \tag{F10}
$$
Together with (F6), this gives tightness in $\ell^1$ by finite
projection and uniform integrability of $\|Y^{(n)}\|_1$.

## 3. The fast equilibrium has a single random coordinate

Use (8), with
$$
 a_i=\lambda d p_i^{d-1}=d p_{i+1}/p_i,\qquad
 R_i=\lambda(S_i^d-p_i^d)-a_i x_i,\quad 0\le R_i\le C x_i^2 .
$$
Let $\mathcal A_n$ be its linear drift matrix, translated by $h$
as in $Y^{(n)}$ and extended by zero outside original rows and
columns $i\ge1$. These operators are uniformly bounded on
$\ell^2(\mathbb Z)$ and converge strongly, first on finitely
supported vectors and then by density, to
$$
 (\mathcal A y)_k=\alpha_{k-1}y_{k-1}-(1+\alpha_k)y_k+y_{k+1},
 \qquad \alpha_k=d P_k^{d-1}.
$$
The exponentials also converge strongly for each fixed time by
the common norm bound and the power series.

For each fixed $v$ on the physical time scale,
$$
  Y^{(n)}(v)=e^{v\mathcal A_n}Y^{(n)}(0)+o_{\mathbb P}(1)
                \quad\text{in }\ell^2.                             \tag{F11}
$$
Indeed variation of constants gives for the integrated remainder
an expected norm bounded by $C_v\sqrt b\sum_i E x_i^2=o(1)$.
The stochastic convolution has expected squared norm bounded by
$C_v b\sum_i 2\Delta_i/n=O_v(\epsilon)$ by orthogonality.
These bounds also justify the integrals by finite truncation of
their inputs.

Take any weak subsequential limit $Y$ in $\ell^1$. By stationarity,
(F11) and strong convergence of the uniformly bounded operators,
$Y$ and $e^{v\mathcal A}Y$ have the same law (equality of the
coordinate laws jointly suffices). The exponential is the forward
semigroup of the irreducible birth-death chain on $\mathbb Z$
with up rates $\alpha_k$ and down rates one. It has invariant
probability $\gamma/G$ by
$\gamma_{k+1}=\alpha_k\gamma_k$. Its rates are bounded; the
usual convergence theorem for irreducible positive recurrent
continuous-time chains gives convergence from each point in
total variation. By $\ell^1$ contraction and approximation by
finite vectors,
$$
              e^{v\mathcal A} y\longrightarrow
                   \frac{\gamma}{G}\sum_k y_k
           \quad\text{in }\ell^1,\qquad v\to\infty
$$
for every signed $y\in\ell^1$. Thus $Y=\gamma Z/G$ almost surely,
where $Z=\sum_k Y_k$; also $Z_n\Rightarrow Z$ along this subsequence.
We next identify the scalar law.

## 4. An exact slow coordinate

Write
$$
 A_i=\prod_{j=1}^{i-1}a_j=d^{i-1}p_i/p_1,\qquad
 c_n=\sum_{i=1}^{h}1/A_i,\qquad w_h=A_h c_n .
$$
For $i\le h$, $A_i\asymp d^{i-1}$. Thus $c_n\to d/(d-1)$
by dominated convergence, and $\epsilon w_h\to\gamma_0$.
Use the prefixes and corrector
$$
 B_i=\sum_{j=1}^i H_j,\qquad Q_n=\frac1{c_n}\sum_{i<h}\frac{B_i}{A_{i+1}},
 \qquad F_n=Z_n-Q_n ,
$$
where the prefix sum over $i$ starts at 1. By (F6),
$\|B_i\|_{L^2}\le C\sqrt{\epsilon d^i}$ for $i\le h$,
so $\|Q_n\|_{L^2}=O(\sqrt\epsilon)$.
The generator $\mathcal L$ satisfies
$$
 \mathcal L B_i=H_{i+1}-H_1-a_i H_i-\sqrt b R_i,\qquad
 \mathcal L Z_n=-H_1.
$$
Division by $A_{i+1}$ and summation telescope to
$$
 \mathcal L F_n=-H_h/w_h+J_n,\qquad
 J_n=\frac{\sqrt b}{c_n}\sum_{i<h}\frac{R_i}{A_{i+1}},\qquad
 E|J_n|\le C\sqrt b/n=o(\epsilon),                                \tag{F12}
$$
using (F6). This corrector avoids having to approximate the
instantaneous number of idle servers at diffusion precision.

For a function $U$ let $\mathcal V(U)$ be the sum of its squared
jump sizes times the respective rates. The coefficient of $H_j$
in $Q_n$ is
$$
 z_j=\frac1{c_n}\sum_{i=j}^{h-1}1/A_{i+1}\in[0,1],\qquad
 z_j\le C d^{-j},
$$
with an empty sum zero. Thus a jump at $j$ changes $F_n$ by
$\pm(1-z_j)\sqrt b/n$. The bracket rate of $Z_n$ is
$\epsilon(\lambda+S_1)$ and the expected bracket contribution
of $H_j$ is $2\epsilon\Delta_j$. Consequently
$$
 E\left|\epsilon^{-1}\mathcal V(F_n)-(\lambda+S_1)\right|
       \le 4\sum_{j<h}z_j\Delta_j=O(\epsilon h)=o(1),\qquad
 E\mathcal V(Q_n)=O(\epsilon^2),                                   \tag{F13}
$$
since $\Delta_j\le1-p_{j+1}\le C\epsilon d^j$.
In particular $\mathcal V(F_n)/\epsilon\to2$ in $L^1$.

For bounded $C^3$ test functions $f$ with bounded derivatives,
stationarity and Taylor expansion give
$$
  0=E\big[f'(F_n)\epsilon^{-1}\mathcal L F_n+
       \tfrac12 f''(F_n)\epsilon^{-1}\mathcal V(F_n)\big]
       +O_f(\sqrt b/n).
$$
Apply (F12), (F13) and the limit from §3, using uniform
integrability of $H_h$ from (F6). We get
$$
                 E[f''(Z)-Z f'(Z)/G]=0 .
$$
Testing with the real and imaginary parts of $e^{itx}$ gives
the characteristic-function equation $\phi'(t)=-Gt\phi(t)$,
so $Z\sim N(0,G)$. This identifies every subsequence and proves
(F1) and the assertion on expected $\ell^1$ norm by (F10).

## 5. Exhausting the covariance bound

To get the bias it is important to exclude rare extra contributions
to the variances. For this keep the slack in the covariance cascade:
$$
 U_i^*=\operatorname{Cov}(T_{i+1},d S_i-S_i^d)\ge0,\qquad
 C_{i+1}=D(C_i-V_i)-\lambda U_i^*+\mu_{i+1}/n.
$$
This is (5) and association. Define the nonnegative costs
$$
          K_i=\frac{n V_i}{D^{i-1}}+\frac{n\lambda U_i^*}{D^i}.
$$
Exactly, for each $i\ge1$,
$$
   \frac{n C_i}{D^{i-1}}
      =\sum_{j\le i}\frac{\mu_j}{D^{j-1}}-\sum_{j<i}K_j,
   \qquad \sum_{j\ge1}K_j\le\sum_{j\ge1}\frac{\mu_j}{D^{j-1}}
                     \longrightarrow\frac{d}{d-1}.                \tag{F14}
$$
The last limit uses dominated convergence at fixed original level.

For $i=h+k$, fixed $k$, (F1) yields
$$
 \begin{split}
 \liminf b V_i&\ge\gamma_k^2/G,\\
 \liminf b U_i^*&\ge(d-\alpha_k)\gamma_k G_{k+1}/G,\qquad
 \liminf b C_i\ge\gamma_k G_k/G .                                 \tag{F15}
 \end{split}
$$
Here is the covariance justification without a moment assumption
on the total. In both variables of a covariance subtract the
deterministic value at the profile $p$ and multiply by $\sqrt b$.
They are increasing functions of the state. Their joint weak
limits follow from (F1), continuity of tail summation in
$\ell^1$, and differentiation of $s\mapsto ds-s^d$ at $P_k$.
Clip each variable to $[-M,M]$; the residual is increasing too,
so by association the covariance can only decrease. Take the
limit for these bounded continuous clips, then $M\to\infty$
in the Gaussian limit. The identical argument works for variance.

Since $\epsilon D^{h+k}\to u d^k$, the lower bound on the
shifted cost $K_{h+k}$ from (F15) is
$$
 \frac{d\gamma_k^2+(d-\alpha_k)\gamma_k G_{k+1}}{u d^k G}
   = L_k'-L_{k+1}',\qquad
 L_k'=\frac{d\gamma_k G_k}{u d^k G}.                              \tag{F16}
$$
The sum over $\mathbb Z$ is **exactly** $d/(d-1)$, since
$L_k'\to0$ at $+\infty$ and $L_k'\to d/(d-1)$ at $-\infty$.
Thus all the lower bounds for the two parts of the shifted costs
are attained, with convergence in $\ell^1$ of the costs after
extension by zero. Indeed any positive excess at a fixed offset
would contradict (F14) summed on a sufficiently large finite
window, and those windows capture the full limiting upper bound.
The partial identity in (F14) then gives
$n C_{h+k}/D^{h+k-1}\to L_k'$. In particular **all** the
inequalities in (F15) are equalities of limits, and also
$n V_j\to0$ at each fixed original level $j$ by tightness of
the shifted costs.

By the bias bound (F5),
$b E x_{h+k}^2\to\gamma_k^2/G$, giving uniform integrability
of each $H_{h+k}^2$. We can now sharpen §2. The lower-bound
argument for $b C_m$ works unchanged with $S_m$ replaced by
$\min(S_m,r/2)$, since $P_J<r/4$ (choose $J$ with slack).
It therefore attains the same limit, and
$b\operatorname{Cov}(T_m,(S_m-r/2)_+)\to0$. Further,
$b E(S_m-r/2)_+\to0$ by the uniform integrability just proved,
as this positive part is bounded by $C_r x_m^2$ and is zero
unless $|x_m|\ge r/4$. Hence $L_n=o(1/b)$. By (F7) and (F6)
we have
$$
        \lim_{K\to\infty}\limsup_n b\sum_{|i-h|>K} E x_i^2=0,       \tag{F17}
$$
which proves the remaining second-moment claims in (F1).

## 6. Uniform removal of the corrector and the slow diffusion

From $nV_j\to0$ at every fixed original level and (F5),
$\|H_j\|_{L^2}=o(\sqrt\epsilon)$ for such $j$.
Since $z_j\le C d^{-j}$, (F6) and dominated convergence give
$\|Q_n\|_{L^2}=o(\sqrt\epsilon)$. Moreover, by (F12),
$$
   \mathcal L Q_n=H_h/w_h-H_1-J_n ,
$$
whose first two terms together have $L^2$ norm $o(\sqrt\epsilon)$,
and $E|J_n|=o(\epsilon)$. Thus
$$
                  \sup_{s\le T/\epsilon}|Q_n(s)|
                                \ \longrightarrow\ 0
                    \quad\text{in probability}.                  \tag{F18}
$$
Indeed at the integer mesh up to $\lceil T/\epsilon\rceil$
use the union bound and stationarity. Between these times the
integral of the first two drift terms over each unit interval,
even taking absolute values before integration, has second
moment $o(\epsilon)$ by Cauchy–Schwarz, so another union bound
suffices. The absolute integral of $J_n$ over the entire horizon
is $o(1)$ in expectation. Finally the martingale part on the
whole horizon has expected bracket $O_T(\epsilon)$ by (F13);
apply Doob's inequality.

Let $\mathcal M_n(t)$ be the martingale for $F_n$ up to physical
time $t/\epsilon$, starting at zero. Its jumps are at most
$\sqrt b/n\to0$, and by (F13) and stationarity its predictable
bracket converges uniformly on $[0,T]$ in probability to $2t$.
The martingale functional CLT gives
$\mathcal M_n\Rightarrow\sqrt2 B$, jointly with $F_n(0)$
converging to an independent $N(0,G)$. For the independence,
tilt by any bounded nonnegative continuous function of $F_n(0)$
with positive limiting mean, normalized to have mean one.
Under each such initial tilt the martingale property and bracket
are unchanged and bracket convergence persists, so the same
Brownian limit holds, proving the joint assertion.

By (F1), (F10), (F6) and $\epsilon w_h\to\gamma_0$ we have
$$
                   E\left|\frac{H_h}{\epsilon w_h}
                                -\frac{F_n}{G}\right|\to0 .
$$
Stationarity permits integration of this absolute error over
bounded accelerated intervals. Thus, uniformly for $t\le T$,
$$
 F_n(t/\epsilon)=F_n(0)+\mathcal M_n(t)
       -\frac1G\int_0^t F_n(s/\epsilon)\,ds+o_{\mathbb P}(1)
$$
by (F12). Continuity of the linear integral equation at continuous
inputs, or Gronwall's inequality, gives the OU limit. Now (F18)
proves (F2). At each fixed accelerated time the difference of
$Y^{(n)}$ from $\gamma Z_n/G$ tends to zero in probability in
$\ell^1$ by stationarity and (F1); the same holds jointly at
any finite set of times. We do not assert path convergence for
the full vector in a uniform norm.

## 7. The first bias and its phase

The mean equation (5) gives the exact recursion
$$
 \mu_{i+1}-p_{i+1}=a_i(\mu_i-p_i)+E R_i,\qquad
 b(\mu_i-p_i)=\sum_{j<i}\frac{A_i}{A_{j+1}}\,b E R_j .             \tag{F19}
$$
For $i=h+k$ with $k$ fixed, the part with $j\le h-K$,
$K>|k|$, is bounded in magnitude by
$$
 C_k n\sum_{j\le h-K}\frac{V_j+(\mu_j-p_j)^2}{D^{j-1}},
$$
because $A_i=O_k(1/\epsilon)$ and $A_{j+1}\asymp D^j$
there. The variance part is negligible as $n$ then $K$ tend
to infinity, by tightness of the shifted costs in §5, and the
squared biases cost $O_k(1/b)$ by (F5). For a fixed offset
$j=h+l$ with $l<k$, Taylor expansion and uniform integrability
of $H_j^2$ give
$$
 b E R_j\ \longrightarrow\ \binom d2 P_l^{d-2}\frac{\gamma_l^2}{G},
 \qquad \frac{A_i}{A_{j+1}}\to\frac{\gamma_k}{\gamma_{l+1}} .
$$
Using $\gamma_{l+1}=d P_l^{d-1}\gamma_l$, the limit in (F19) is
$$
       \frac{(d-1)\gamma_k}{2G}\sum_{l<k}\frac{\gamma_l}{P_l}
              =\frac{\gamma_k t_k}{2G}.
$$
The left tail of the scaled bias sequence is summably small
by (F5). On the right, $a_i\le\kappa<1$ for $i\ge m$.
For any $K>J$, iterating the first equation of (F19) bounds
the sum of absolute scaled biases on $i\ge h+K$ by
$$
 \frac{b|\mu_{h+K}-p_{h+K}|+C b\sum_{i\ge h+K} E x_i^2}{1-\kappa}.
$$
This vanishes in the iterated limit by the pointwise formula and
(F17). This proves (F3) and hence (F4).

Write $G(u)=\sum_k t_k e^{-t_k}$. It is multiplicatively
$d$-periodic, and the coefficient in (F4) is
$$
                   \frac12\left(1-\frac{d}{d\log u}\log G(u)\right)
$$
by locally uniform termwise differentiation. Its average over a
period in $\log u$ is $1/2$. The function $G$ is nonconstant:
its Fourier coefficient at frequency $\omega=2\pi/\log d$
in the $\log u$ variable is
$$
    \frac{(d-1)^{-i\omega}}{\log d}
           \int_0^\infty e^{-s}s^{-i\omega}\,ds
     =\frac{(d-1)^{-i\omega}}{\log d}\,\Gamma(1-i\omega)\ne0 ,
$$
by unfolding the sum, where $\Gamma$ here is Euler's gamma
function. Hence the logarithmic derivative cannot be constant
either. In particular a phase-independent constant $1/2$ is
not the exact joint first-order asymptotic, even for $d=2$.

## 8. Sampling without replacement

All three conclusions hold also when the $d$ sampled queues
are distinct, with the **same** $p_i$ and phase functions.
Here are the changes, including the input estimates, since one
must no longer assume that each mean bias has positive sign.

For $n\ge d$ put $\psi_n(k/n)=(k)_d/(n)_d$ at grid points,
using falling factorials, and interpolate linearly. Replace
$s^d$ in the stochastic rates by $\psi_n(s)$, but leave the
deterministic profile, $a_i$, and all scalings unchanged.
The slopes on the $k$th grid interval are
$d(k)_{d-1}/(n-1)_{d-1}$, lying in $[0,d]$ and differing from
$d s^{d-1}$ by $O_d(1/n)$ uniformly on that interval (compare
the factors, with the finitely many $k<d-1$ handled directly).
Since the endpoints agree,
$$
             |\psi_n(s)-s^d|\le C\min(s,1-s)/n .                  \tag{F20}
$$
The drift proof of finite moments still works with the first
sample; the communicating class reached from zero is closed
and all states can empty, so there is a unique stationary law.
The order coupling and semigroup proof of association are
unchanged. In (5), use $\psi_n$ instead of the power. The
function $ds-\psi_n(s)$ is increasing, so all covariance
bounds in (F5) remain valid, and
$1-\mu_i\le\epsilon v_i$ follows inductively by the slope
bound. For the final tail-mass estimate of (F5) use
$\psi_n(s)\le s^d$ on grid points, since successive draws
without replacement have decreasing success probabilities.

Taylor's inequality and (F20) give
$$
    |\mu_{i+1}-p_{i+1}|
       \le D|\mu_i-p_i|+C V_i+C E\min(S_i,1-S_i)/n .
$$
Since $\mu_1=p_1$ and $\sum D^{1-i}=O(1)$, the absolute
bias in (F5) has the same upper bound. This proves (F6).
In (8), replace $R_i$ by
$$
 \widetilde R_i=R_i+\lambda(\psi_n(S_i)-S_i^d).
$$
The extra term has weighted expected absolute sum over
$i\le h+J$ with weights $D^{1-i}$ bounded by
$C_J\epsilon(h+J)/n=o(1/n)$, using
$1-\mu_i\le\epsilon v_i$. This suffices both for (F12) and
the early levels in (F19). Its entire expected absolute sum is
$O(1/n)$: sum the deficits up to $m$ and the means beyond,
using $E T_m=O_J(1)$. Thus it is negligible in (F11), in
each fixed-offset Taylor limit and in the right-tail sum in §7.

For (F7) take $f(s)=\lambda\psi_n(\min(s,r))$ and
$e_i=\lambda\psi_n(S_i)-f(S_i)$. Enlarge $\kappa$ slightly,
keeping it below one, to bound all the low slopes for large $n$.
The same nonnegative decreasing excess and (F8) work. The
linear equation now has also the deterministic forcing
$\delta_{i-1}-\delta_i$,
$\delta_i=\lambda(\psi_n(p_i)-p_i^d)$, $i>m$.
Its expected $\ell^1$ cost is bounded by
$C\sum_{k\ge1} k(|\delta_{m+k-1}|+|\delta_{m+k}|)=O_J(1/n)$
by (F20) and geometric decay of $p_i$ beyond $m$. This fits
both estimates in (F7). In (F13) use
$\Delta_j\le1-\mu_{j+1}\le\epsilon v_{j+1}$.
Lastly replace $dS_i-S_i^d$ in §5 by $dS_i-\psi_n(S_i)$;
the limiting scaled centered variable is unchanged by (F20)
since $\sqrt b/n\to0$. The preceding proofs now apply throughout.

