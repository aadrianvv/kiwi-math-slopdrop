# The order of the exceptional set in the Maier–Tenenbaum theorem

For every fixed $b>0$ let
$$
R_b(N)=\#\{1\le n\le N:\ \text{there are no divisors }d<d'\text{ of }n
\text{ with } \log(d'/d)\le b\}.
$$
Set
$$
\lambda=\frac1{\log 3},\qquad s=\frac{\log\log3}{\log3},\qquad
\beta=1-\lambda-s=0.00415\ldots .
$$

**Theorem.** For large $N$,
$$
\boxed{\displaystyle R_b(N)\asymp_b\frac{N}{(\log N)^\beta(\log\log N)^{3/2}}.} \tag{1}
$$
The same order holds with a strict inequality in the excluded ratio condition, by comparison using $b/2$ and $b$.

For $b=\log2$, see the bounds attributed to André Stef's thesis in [Tenenbaum, *Some of Erdős' unconventional problems in number theory, thirty-four years later*, p. 4, equation (8)](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=4) and [Stef–Tenenbaum, *Entiers lexicographiques* (1998), p. 3](https://tenenb.perso.math.cnrs.fr/PPP/NbsLexicographiques.pdf#page=3). They record the lower bound with exponent $\beta+o(1)$ and the upper bound $N\exp(-c\sqrt{\log\log N})$. Here the exponent and the next logarithmic power are matched. This is not a new resolution of the original density-one conjecture, settled by Maier and Tenenbaum, nor an asymptotic equivalent.

The weaker matching-log-exponent estimates are in the [preceding companion](EXCEPTIONAL.md).

The key is an energy estimate at the critical change of prime intensity. The normalized energy of a ternary sum distribution is nondecreasing when a prime is added. A fractional power of it, however, becomes a supermartingale after killing close ratios and adding a variance correction. The correction compensates for configurations in which the previous signed sums are spread far beyond the largest individual summand. A coupling paid for by the strict drift inequality then reduces the second logarithmic power to a centered random-walk ballot estimate.

## 1. A killed energy inequality

Fix $h>0$ and start at $U\ge h$. On $(U,\infty)$ take a Poisson process of intensity $\lambda\,dy/y$ with ordered points $y_1<y_2<\cdots$. Say we survive through step $i$ if
$$
\left|\sum_{j\le i}\epsilon_j y_j\right|>h/2
\qquad\text{for all nonzero }\epsilon\in\{-1,0,1\}^i.
$$
Denote this event by $B_i$, with $B_0$ certain. For a fixed realization of the points through step $i$, let $f_i$ be the probability density of the sum with independent uniform ternary signs, plus an independent uniform variable on $[-h/2,h/2]$. Thus $f_0$ is just the box density. Write
$$
E_i=\int f_i^2,\quad L_i=1/E_i,\quad Q_i=3^i h E_i,\qquad
C_i(z)=\int f_i(x)f_i(x+z)\,dx.
$$
For $i\ge1$ put
$$
u=y_i,\quad q=\frac{\operatorname{Var}(f_{i-1})}{u^2},\qquad
\psi(q)=\frac3{100}q^2.
$$
Use the slightly enlarged power $\sigma=0.086>s$. Put
$$
a_i=\frac{\lambda L_i}{2u},\qquad F_i=Q_i^\sigma(1+a_i\psi(q)).
$$
We claim that the following sequence is a supermartingale from step one, with strict slack:
$$
H_i=1_{B_i}F_i. \tag{2}
$$

Indeed, given the history, the next point $y>u$ has density $(\lambda/u)(y/u)^{-d}$ for $d=1+\lambda$. Adding this point averages three translates of $f_i$, whence
$$
r=\frac{Q_{i+1}}{Q_i}=1+\frac{4C_i(y)+2C_i(2y)}{3E_i}\in[1,3],
\qquad L_{i+1}=\frac{3L_i}r. \tag{3}
$$
In particular $L_i\le3L_{i-1}$. We estimate the three contributions to the one-step change on $B_i$.

**Killing.** If $y-u$ belongs to the positive half of the support of $f_{i-1}$, survival fails, by taking coefficients of opposite sign on $y$ and $u$. Put $A=\operatorname{supp}(f_{i-1})$. The conditional probability of killing is at least
$$
\frac{\lambda}{2u}\int_A(1+|x|/u)^{-d}dx
\ \ge\ \frac{\lambda L_{i-1}}{2u}(1+\sqrt q)^{-d}
\ \ge\ \frac{\lambda L_i}{2u}\frac{1}{3(1+\sqrt q)^2}. \tag{4}
$$
The middle bound follows by Cauchy–Schwarz with $f_{i-1}$ and the square root of the weight, followed by Jensen applied to $(1+z)^{-d/2}$ and $\mathbb E|x|/u\le\sqrt q$ under this centered density. The last step uses $d<2$.

**Energy growth.** Since $r^\sigma\le1+\sigma(r-1)$, the unconditional extra contribution from the power in (2), in units of $Q_i^\sigma$, is bounded by $\sigma\mathbb E(r-1)$ conditionally on the history, even without imposing survival. Let $D_i$ be the difference of two independent samples from $f_i$, so its symmetric density is $C_i$. Changing variables in the two integrals of (3) gives
$$
\mathbb E(r-1)=\frac{\lambda L_i}{2u}\mathbb E\,g(|D_i|/u),
\qquad
g(z)=\frac43 z^{-d}1_{\{z\ge1\}}+\frac13(2/z)^d1_{\{z\ge2\}}
$$
with $g(0)=0$. The final sign difference in $D_i/u$ is an independent integer $j\in[-2,2]$ with probabilities $(3-|j|)/9$. Hence
$$
\mathbb E\,g(|D_i|/u)\le
\sup_{z\ge0}\frac19\sum_{j=-2}^2(3-|j|)g(|z+j|)<0.79. \tag{5}
$$
Here is a direct check. Between successive integers each summand is convex, and at the endpoints its value is no smaller than the one-sided limits. Thus test integer $z$. We have $g(1)=4/3$ and $g(2),g(3),g(4),g(5)$ less than $0.70,0.325,0.19,0.14$ respectively by $d>1.9$ (or raise the individual power comparisons to the tenth power). The averages at $z=0,1,2,3$ are then less than $0.75,0.79,0.63,0.47$ respectively. For $z\ge4$ each term is at most $0.70$ before weighting. Since $\sigma=0.086$, the expected extra contribution is less than $0.068\,\lambda L_i/(2u)$.

**Variance correction.** The next value of the variance parameter is $(q+2/3)(u/y)^2$. In the correction term of $H_{i+1}/Q_i^\sigma$, use (3), $r^{\sigma-1}\le1$, and omit killing. Its expectation is at most
$$
\frac{\lambda L_i}{2u}\frac3{100}(q+2/3)^2\,3\mathbb E(u/y)^5
=\frac{\lambda L_i}{2u}\frac3{100}(q+2/3)^2\,\frac{3\lambda}{5+\lambda}.
$$
The last ratio is less than $0.463$.

It therefore suffices for (2) that for $q\ge0$
$$
\frac{1}{3(1+\sqrt q)^2}+\frac3{100}\left(q^2-0.463(q+2/3)^2\right)-0.068\ge0. \tag{6}
$$
The first summand is convex. Replacing it by its tangent at $q=36/25$ gives a quadratic with leading coefficient $0.01611$, linear coefficient in $(-0.04461,-0.04460)$ and constant term exceeding $0.03226$. Its discriminant is negative, verifying (6) by rational arithmetic. The numerical bounds on the constants above already follow from $1.09861<\log3<1.09862$ and $0.09404<\log\log3<0.09406$, for example by the power series for $2\operatorname{arctanh}((x-1)/(x+1))$. This proves (2), trivially also on $B_i^c$. All quantities are integrable for fixed $i$ since $u\ge U$ and earlier points are at most $u$.

## 2. Coupling the surviving kernel to the centered walk

Write $\nu(dx)=\lambda e^{-\lambda x}dx$ on $x>0$. The successive logarithmic increments $\log(y_{i+1}/y_i)$ have this law, independently, starting at $y_0=U$. At a fixed surviving history with $i\ge1$ write $a=a_i$, $D=1+a\psi(q)$, and define the transition density relative to $\nu$ by
$$
k(x)=1_{B_{i+1}}F_{i+1}/F_i,\qquad y_{i+1}=u e^x .
$$
Let $\rho=a(1+q^2)/D$. We will use two uniform estimates, for some fixed $B,c,C>0$:
$$
\begin{aligned}
\int_0^B (1-k)_+\,d\nu-\int_0^\infty(k-1)_+\,d\nu &\ge c\rho,\\
\int_0^\infty(1+x)e^{x/2}(k-1)_+\,d\nu &\le C\rho . \tag{7}
\end{aligned}
$$
Indeed the left-hand side of (6) is bounded below by $c_0(1+q^2)$ for a fixed $c_0>0$, since its tangent-based quadratic is strictly positive with positive leading coefficient. The first line of (7) amounts to estimating the loss $1-\int k\,d\nu$ after replacing $k$ by $\max(k,1)$ on $x>B$. To check this modification, put $v=e^{-x}=u/y$. The modified density times $D$ is at most
$$
1-1_{\{B_{i+1}^c,\ x\le B\}}+a\psi(q)1_{\{x>B\}}
+\sigma(r-1)+3av\psi\big((q+2/3)v^2\big).
$$
This is (3) with $r^{\sigma-1}\le1$, and also bounds $D$ on $x>B$. Truncating the killing integral in (4) at $x=B$ loses at most $2a e^{-dB/2}/3$ in the **final lower bound** there. In fact, in the integral of $f_{i-1}$ times the square root of the weight, the omitted part where $|z|>u(e^B-1)$ is at most $e^{-dB/2}$; use $(w-\eta)_+^2\ge w^2-2\eta$ for $0\le w\le1$, and $L_{i-1}\ge L_i/3$ on the remaining nonnegative bound. The term from $a\psi(q)1_{\{x>B\}}$ costs $a\psi(q)e^{-\lambda B}$. Taking $B$ large absorbs both losses in the strict slack and gives the first line of (7).

For the second line,
$$
D(k-1)_+\le \sigma(r-1)+3av\psi\big((q+2/3)v^2\big).
$$
The second term with the indicated weight has integral $O(a(1+q^2))$. For the first, in the two integrals of $C_i(y)$ and $C_i(2y)$ from (3), the factor $(1+x)e^{x/2}e^{-d x}$ is bounded and $\int_{\mathbb R} C_i=1$. Thus the weighted contribution is $O(L_i/u)=O(a)$, proving (7).

Let $\delta(z)=1_{\{z\le B\}}(1-k(z))_+$ and $d_0=\int\delta\,d\nu$. By (7), $d_0>0$ and for some sufficiently small $\alpha>0$ independent of the history,
$$
\int e^{\alpha(B+x)}(k(x)-1)_+\,d\nu(x)\le d_0. \tag{8}
$$
Use $e^{\alpha(B+x)}-1\ll_B\alpha(1+x)e^{x/2}$ for $\alpha\le1/2$. Given a **base** increment $z$ of law $\nu$, assign the following subprobability kernel to the actual increment $x$:
$$
\mathcal K_z(dx)=(1-\delta(z))\,\delta_z^{\rm point}(dx)
+\frac{\delta(z)}{d_0}(k(x)-1)_+\,d\nu(x), \tag{9}
$$
where $\delta_z^{\rm point}$ is unit mass at $z$. Its marginal after integrating $z$ dominates $k(x)\,d\nu(x)$, since the density is $1-\delta(x)+(k(x)-1)_+$. Moreover for **every** $z$,
$$
\int e^{\alpha|x-z|}\mathcal K_z(dx)\le1
$$
by (8), as replacements occur only for $z\le B$. For a nonsurviving history simply take $x=z$; the kernel to be dominated after death can be taken to be zero.

At the initial step take $x_1=z_1$. Here $Q_1=1$, $L_1=3h$, $q\le1/12$ and $F_1\ll1$ since $U\ge h$. For $k$ steps take independent base increments $z_j$ of law $\nu$ and apply (9) in order using the changing actual history. Conditional on the entire base path, the resulting measure on actual paths satisfies
$$
\int e^{\alpha\Delta}\le1,\qquad
\Delta=\sum_{j=1}^k|x_j-z_j|, \tag{10}
$$
by iterated integration. After averaging the base path this measure dominates the surviving path law under intensity $\lambda$ weighted by $F_k/F_1$, by telescoping the kernels. In particular for any nonnegative path functional $G$,
$$
\mathbb E_\lambda[1_{B_k}G]\ll
\mathbb E_{\rm base}\int G/F_k\qquad(k\ge1), \tag{11}
$$
where $F_k$ is defined from the points also for dead histories. The right side uses the above subprobability measure. This conditional exponential control avoids a loss of ballot exponents from a Hölder inequality.

## 3. Ballot estimates

We use the following elementary estimates for either sign of the centered increments
$$
\log3-z,\quad z\sim\nu,\qquad\text{or}\qquad
1-W,\quad W\sim\operatorname{Pois}(1).
$$
For a walk from $x\ge0$, the probability of remaining nonnegative through $n$ steps is $O((1+x)/\sqrt{n+1})$. To see this, for $n\ge1$ put $R=\sqrt n$ and suppose $x<R$. Stop on exiting $[0,R)$. The exit time has finite expectation (a long enough string of steps bounded away from zero in one direction suffices). On either side the overshoot has bounded first and second moments, uniformly also conditional on the side: a bounded jump direction is immediate, the exponential law is memoryless, and the Poisson upper tail conditional on exceeding an integer threshold has uniformly bounded excess moments by the successive mass ratios. Applying the mean martingale gives probability $O((1+x)/R)$ of exiting at the top. Hence the expected square of the exit position is $O((1+x)R)$, so the mean exit time is $O((1+x)R)$ by the square martingale. These identities follow also by stopping at bounded times and passing to the limit, using the bounded pre-exit positions and integrable squared overshoot. Markov's inequality proves the estimate.

The probability of the same survival and ending in $[y,y+1]$ for $y\ge0$ is
$$
\ll (1+x)(1+y)(n+1)^{-3/2}. \tag{12}
$$
Split the steps into three nearly equal groups. The first must survive from $x$, and the reversed and negated last group must survive from $y+1$, since the actual endpoint is no higher. Given these groups the middle sum lies in an interval of length one, of probability $O(1/\sqrt{n+1})$ by the gamma density or Poisson mass bound and Stirling. Bounded $n$ are immediate.

Now use the base path
$$
T_j=\sum_{i=1}^j z_i,\quad S_j=j\log3-T_j,\quad S_0=T_0=0,\quad
M_k=\max_{0\le j\le k}S_j,\quad
A_j=1+\sum_{i=1}^j e^{T_i-T_j}.
$$
If $J$ is the first index attaining $M_k$, then for every fixed $\eta>0$,
$$
\mathbb E_{\rm base}[e^{-\eta(M_k+|S_k|)} A_J]\ll_\eta(k+1)^{-3/2}. \tag{13}
$$
Here are details of the extra local factor $A_J$. Restrict to $M_k\in[m,m+1)$ and $|S_k|\in[l,l+1)$ with $m,l$ nonnegative integers. Sum over $J=j$. For the summand $e^{T_{j-r}-T_j}$ in $A_j$ with $0\le r<j$ (use $r=0$ also for the initial $1$, even if $j=0$), first fix the $r$ increments immediately before and through $j$. The path through $j-r$ stays below $m+1$ and its endpoint is constrained to an interval of length one by $S_j\in[m,m+1)$. Its distance below $m+1$ is at most $1+r\log3$, since each increment of $S$ is at most $\log3$. Thus (12), reflected about $m+1$, bounds the prefix probability by
$$
O((m+2)(r+1)(j-r+1)^{-3/2}).
$$
The suffix after $j$ starts within one of this ceiling and ends in at most two unit intervals at distance at most $m+l+2$ below it. Its conditional probability is $O((m+l+3)(k-j+1)^{-3/2})$. Intervals crossing the ceiling can just be clipped. The mean weight of the intervening $r$ increments is $(\lambda/(1+\lambda))^r$. Multiplication and summation in $j,r$ give
$$
O\big((m+2)(m+l+3)(k+1)^{-3/2}\big),
$$
since the convolution of two sequences $(i+1)^{-3/2}$ is $O((k+1)^{-3/2})$ by splitting at the midpoint, and the intervening sequence decays exponentially. Sum with $e^{-\eta(m+l)}$ to obtain (13).

## 4. The survival probability in a logarithmic interval

For unit intensity $dy/y$ on $(U,Ue^m]$ let $K$ be the number of points. We claim, uniformly in $U\ge h$ and $m\ge0$,
$$
\Pr_1(B_K)\ll (U/h)^\sigma e^{-\beta m}(1+m)^{-3/2}. \tag{14}
$$
The likelihood of unit intensity relative to $\lambda$ on this interval is $e^{-(1-\lambda)m}3^{sK}$. For $k\ge1$, write $\tau_j=x_1+\cdots+x_j=\log(y_j/U)$ for the actual arrival times. The contribution of exactly $k$ points to the left side, after extracting $e^{-\beta m}$, is
$$
\mathbb E_\lambda[1_{B_k}e^{sD_0}1_{\{w\ge0\}}e^{-\lambda w}],
\qquad D_0=k\log3-m,\qquad w=m-\tau_k. \tag{15}
$$
Here $e^{-\lambda w}$ accounts for no more arrivals by $m$. The $k=0$ contribution before extracting $e^{-\beta m}$ is $e^{-m}$.

We give two deterministic estimates for $1/F_k$ in (11). First,
$$
F_k\gg \max\left(1,\ (h/U)^\sigma\exp(\sigma(k\log3-\tau_k))\right). \tag{16}
$$
In fact $Q_i$ is nondecreasing by (3) and $Q_0=1$. At step $k$, $1+a_k\psi(q)\gg(L_k/y_k)^\sigma$. For $q\ge1$ this follows from the linear term in $L_k/y_k$ in that expression. For $q<1$ the variance of $f_k$ is $(q+2/3)y_k^2$, so $L_k\ll y_k$ by Chebyshev and Cauchy–Schwarz on an interval of length $O(y_k)$ carrying at least half the mass. This proves (16).

Second, use the base maximum index $J$ in (13). By the support bound, $L_J\le h+2\sum_{i\le J}y_i\le 3U e^{T_J+\Delta} A_J$. Thus
$$
1/F_k\le Q_J^{-\sigma}\ll(U/h)^\sigma A_J^\sigma e^{-\sigma M_k+\sigma\Delta}. \tag{17}
$$
This includes $J=0$. Bounds (16)–(17) require no survival assumption.

On $w\ge0$, $k\log3-\tau_k=D_0+w$. Consequently (16) gives
$$
e^{sD_0}/F_k\ll (U/h)^\sigma e^{sD_0-\sigma(D_0)_+}.
$$
Take the geometric mean of this bound with weight $1-\theta$ and (17) multiplied by $e^{sD_0}$ with weight $\theta$. Choose $\theta>0$ small enough that $(1-\theta)\sigma>s$ and $\theta\sigma<\alpha/2$. Then for a fixed $c_1>0$,
$$
e^{sD_0-\lambda w}/F_k
\ll (U/h)^\sigma A_J\exp(-c_1|D_0|-\theta\sigma M_k-\lambda w+\theta\sigma\Delta).
$$
Since $|S_k|\le |D_0|+w+\Delta$, this is at most
$$
O\left((U/h)^\sigma A_J e^{-\eta(|D_0|+M_k+|S_k|)}e^{\alpha\Delta}\right)
$$
for sufficiently small fixed $\eta>0$. Apply (11), then (10) conditionally on the entire base path, then (13). We conclude that (15) is
$$
\ll (U/h)^\sigma e^{-\eta|k\log3-m|}(k+1)^{-3/2}.
$$
Sum over $k$. For $k\ge m/(2\log3)$ use $(k+1)^{-3/2}\ll(1+m)^{-3/2}$ and the summable exponential kernel; the remaining range has exponential decay in $m$. This proves (14).

## 5. Independent prime marks without a loss at the small end

Take $h=b$ fixed. Mark primes independently with probabilities $1/p$. For $V\ge4$ let $\mathcal B(V)$ be the event that there is no nonzero signed sum of distinct marked prime logarithms $\log p\le V$ of absolute value at most $b$, signs in $\{-1,0,1\}$. We claim
$$
\Pr(\mathcal B(V))\ll_b V^{-\beta}(1+\log V)^{-3/2}. \tag{18}
$$

Fix $U\ge\max(4,b)$, and for $V\ge U$ use only the $J=\lfloor\log(V/U)\rfloor$ complete shells $(Ue^j,Ue^{j+1}]$, $0\le j<J$. Realize the marks by positive Poisson counts of means $-\log(1-1/p)$. Independently across shells, couple the logarithms in each shell to a continuous process of intensity $dy/y$. In shell $j$ partition into cells of length $b/(10(j+1)^4)$ with a possibly shorter last cell. The prime number theorem with the de la Vallée Poussin remainder gives by partial summation
$$
\sum_{\log p\le z}-\log(1-1/p)=\log z+c_2+O(e^{-c_3\sqrt z}).
$$
The mean counts per cell therefore differ by $O(e^{-c_3\sqrt{Ue^j}})$. Couple by a common Poisson count of the smaller mean and an independent excess in each cell, then sample the locations with the appropriate conditional laws.

Call a shell bad if a cell count differs, a prime repeats, or the continuous count exceeds $(j+1)^2$. The bad probability $p_j$ decays faster than every exponential in $j$: the three bounds are respectively
$$
O_b\left((j+1)^4 Ue^j e^{-c_3\sqrt{Ue^j}}\right),\qquad
O(e^{-Ue^j}),\qquad
\Pr(\operatorname{Pois}(1)>(j+1)^2).
$$
In good shells we may match the points cell by cell; over any set of good shells the total error in any signed sum is at most $(b/10)\sum_{j\ge0}(j+1)^{-2}<b/2$. Thus on $\mathcal B(V)$ the continuous process on the suffix **after the last bad shell** must survive with width $h=b$. This requires no conditional approximation given that the suffix is good: for an upper bound retain only badness of the final bad shell and continuous survival in the subsequent shells, which are independent events. If all shells are good apply (14) directly. Otherwise sum using (14) on each possible suffix:
$$
\Pr(\mathcal B(V))\ll_b e^{-\beta J}(1+J)^{-3/2}
+\sum_{j=0}^{J-1} p_j e^{\sigma(j+1)}e^{-\beta(J-j-1)}(J-j)^{-3/2}.
$$
Because $(1+J)/(J-j)\le j+2$, the estimate (18) follows, also for bounded $V$ by changing the constant.

## 6. Returning to typical integers without a loss at the large end

Let $X=\log N$. Discard $n\le\sqrt N$ and the $O((1+\log N)^{O(1)})$ integers supported on the fixed primes below $e^4$. For each remaining exceptional $n$ put $n=pd$ where $p$ is the largest prime divisor, and split according to
$$
V/2<\log p\le V,\qquad V=X/2^j,\qquad j\ge0,\quad V\ge4 .
$$
All prime factors of $d$ are at most $e^V$, and $\log d\ge X/2-V$. Since the integer is exceptional, the prime support of $d$ satisfies $\mathcal B(V)$. For fixed $d$ the number of possible $p$ is $O(N/(dV))$ by the prime number theorem, using $N/d>e^{V/2}$ whenever there is a choice. By Rankin's bound the count in this class is at most a constant times
$$
\frac{N}{V} e^{-X/(2V)}
\sum_{\substack{p\mid d\,\Rightarrow\,p\le e^V\\ \operatorname{supp}(d)\text{ satisfies }\mathcal B(V)}}
d^{-1+1/V}, \tag{19}
$$
where an absolute factor $e$ is absorbed. The full Euler product without the support restriction is
$$
\prod_{p\le e^V}(1-p^{-1+1/V})^{-1}\ll V
$$
by Mertens, since $\sum_{p\le e^V}(p^{1/V}-1)/p\ll V^{-1}\sum_{p\le e^V}(\log p)/p\ll1$, and the higher powers are uniformly summable for $V\ge4$. Normalizing by this product gives independent prime support marks of probabilities $p^{-1+1/V}\ge1/p$. The event $\mathcal B(V)$ is decreasing, so (18) bounds its probability from above. Thus (19) is
$$
\ll_b N e^{-2^{j-1}} V^{-\beta}(1+\log V)^{-3/2}.
$$
This sums to the desired upper bound since $(1+\log X)/(1+\log V)\le1+j\log 2$.

## 7. A matching lower bound

We first record a bridge estimate for independent $W_j\sim\operatorname{Pois}(1)$, $1\le j\le k$. Write $D_j=j-\sum_{i\le j}W_i$. For a fixed sufficiently large absolute $C$, the event
$$
D_j\ge0\ (0\le j\le k),\quad D_k=0,\quad
\sum_{j=0}^k3^{-D_j}\le C,\qquad \sum_{j=1}^k W_j3^{j-k}\le C \tag{20}
$$
has probability $\gg (k+1)^{-3/2}$. Indeed the first two conditions have at least this probability: given $D_k=0$, a cyclic rotation starting at a minimum of the partial sums succeeds, and $\Pr(D_k=0)\asymp(k+1)^{-1/2}$ by Stirling. Conditional on this nonnegative bridge the probability of $D_j=d$ is by (12) applied to both pieces at most
$$
O\left((1+d)^2\frac{(1+k)^{3/2}}{(1+j)^{3/2}(1+k-j)^{3/2}}\right).
$$
This bounds the conditional expectation of the first sum in (20) by a constant after summing against $3^{-d}$. For $j\ge k/2$ use instead the unconditioned suffix point probability $\Pr(\operatorname{Pois}(k-j)=k-j+d)$ in place of the second survival bound. The conditional probability is then $O((1+d)\Pr(\operatorname{Pois}(k-j)=k-j+d))$, giving conditional mean $D_j\ll1+k-j$ by the second centered moment. For $j<k/2$ use $D_j\le j$. Since $W_j\le1+D_{j-1}$, the second weighted sum also has bounded conditional mean. Markov proves (20).

Now choose a sufficiently large **fixed** $U$ depending only on $b,C$ and take
$$
k=\left\lfloor\frac{\log(X/(8CU))}{\log3}\right\rfloor .
$$
Use the shells $U3^{j-1}<\log p\le U3^j$, $1\le j\le k$. Give each prime weight $1/p$, with total $w_j=\log3+O(\exp(-c\sqrt{U3^{j-1}}))$ per shell by the prime estimate. For each vector of nonnegative integer counts satisfying (20), sample that many independent prime labels in each shell proportionally to these weights. List the labels in shell order, keeping sampling order within a shell. Conditional on all other labels, the probability of a label in shell $j$ having logarithm in a fixed interval of length $2b$ is $O_b(1/(U3^{j-1}))$. For largest nonzero sign at index $i$, there are $2\cdot 3^{i-1}$ signed assignments. The union bound gives probability of any nonzero signed sum in $[-b,b]$ at most
$$
\ll_b\sum_{j=1}^k \frac{3^{j-D_j}}{U3^{j-1}}\ll_b C/U.
$$
Take $U$ so large that this is at most $1/2$. The forbidden sums include all repetitions of labels. The resulting successful squarefree products $d$ satisfy $\log d\le C U3^k\le X/8$ by (20).

For each such count vector the sum of $1/d$ over successful products is at least half of $\prod_{j=1}^k w_j^{W_j}/W_j!$, dividing out permutations within shells. Since $W_j\le j$ on (20), the displayed product is uniformly comparable to $(\log3)^k/\prod W_j!$ by the summable shell errors. Sum over the vectors and apply (20) under the mean-one law:
$$
\sum_d\frac1d\gg_b(e\log3)^k(k+1)^{-3/2}
\gg_b X^{1-\beta}(\log X)^{-3/2}.
$$
Adjoin a prime $p\in(N/(2d),N/d]$. There are $\gg N/(d X)$ choices uniformly by the prime number theorem. As $p/d\to\infty$ uniformly, no new close ratio is introduced and the resulting integers are distinct by their largest prime. This proves the lower bound in (1).
