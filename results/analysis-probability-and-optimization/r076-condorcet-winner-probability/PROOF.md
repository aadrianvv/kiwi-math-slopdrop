# The Condorcet winner probability at arbitrary joint growth rates

Research draft, 12 December 2026. This is a proposed proof, pending independent review.

## Statement

Let $m$ voters independently choose uniform strict rankings of $n$ candidates.
Write $Q_{m,n}$ for the probability that some candidate beats every other
candidate by a strict majority. Put
$$
 k=\lceil m/2\rceil,\qquad \epsilon=2k-m,\qquad
 a(t)=1-e^{-t},\qquad b(t)=\int_0^1\frac{u(1-u)}{1-a(t)u}\,du .
$$

**Theorem.** As $m,n\to\infty$ at arbitrary relative rates, let $t>0$ solve
$$
 \frac{\log n}{m}=d_m(t):=\frac{k}{m}t+\int_0^1\log(1-a(t)u)\,du
 =\frac{k}{m}t-1+\frac{t}{e^t-1}.
$$
Then
$$
 \boxed{\displaystyle
 Q_{m,n}\sim \frac{\sqrt{6\pi m}}{18n}
             \frac{a(t)}{b(t)} e^{\epsilon t}.}
 \tag{1}
$$
Indeed $d_m(0)=0$ by continuity, $d'_m(t)=\epsilon/(2m)+a(t)b(t)$,
and $d_m$ tends to infinity. At the two ends this gives
$$
\begin{array}{ll}
 \log n=o(m) & Q_{m,n}\sim \sqrt{8\pi\log n}/n,\\[3pt]
 m=o(\log n) & Q_{m,n}\sim
   \dfrac{\sqrt{6\pi m}}9\,e^{2\epsilon}n^{-1+\epsilon/k}.
\end{array}
$$
Here $b(0)=1/6$, $b(\infty)=1/2$. In the first range
$t\sim\sqrt{12\log n/m}$ by Taylor expansion, and in the second
$t=(\log n+m)/k+o(1)$. The parity effect is already of constant
order when $\log n$ is comparable to $m$.

For example, the constant $C_k$ in [Sauermann's fixed-electorate
asymptotic](https://arxiv.org/abs/2203.13713) for $m=2k-1$ satisfies
$$
 C_k\sim e^2\sqrt{12\pi k}/9 .
$$
Choose $n=n(k)\ge e^{k^2}$ sufficiently large that the fixed-$k$
equivalent $C_k n^{-1+1/k}$ holds within relative error $1/k$, and
apply the second range. The same diagonal argument in the first
range gives $Q_n:=\lim_{m\to\infty} Q_{m,n}\sim\sqrt{8\pi\log n}/n$
(the fixed-$n$ limit exists by the multivariate central limit theorem).

## Slice coordinates

Generate the rankings by independent uniform scores on $(0,1)$, lower
scores preferred. Given one candidate's score vector $x$, a particular
rival prevents a strict win with probability $L(x)=\Pr_x(S\ge k)$,
where $S$ sums independent Bernoulli variables of parameters $x_i$.
The rivals are conditionally independent and there can only be one
strict winner. Thus the usual integral is
$$
 Q_{m,n}=n\int_{(0,1)^m}(1-L(x))^{n-1}\,dx.
$$

On $\mathcal S=\{y\in(0,1)^m:\sum y_i=k\}$ use measure
$dy=dy_1\cdots dy_{m-1}$, eliminating $y_m$. For $s\in\mathbb R$ set
$$
 x_i=\frac{e^{-s} y_i}{1-a(s)y_i},\qquad V=\sum y_i(1-y_i),\qquad
 D=ks+\sum_i\log(1-a(s)y_i).
$$
This parametrizes the cube uniquely for $m\ge 3$, since the inverse
shift increases the coordinate sum strictly from zero to $m$.
The absolute Jacobian is
$$
 V\prod_i\frac{e^{-s}}{(1-a(s)y_i)^2}=V e^{-2D+\epsilon s}.
$$
Indeed after removing the indicated row factors the first $m-1$
columns are $e_i-e_m$ and the last has entries $-y_i(1-y_i)$.

Write $p_j=\Pr_y(S=k+j)$ and
$$
 H=\sum_{j\ge0}p_j e^{-sj},\qquad
 B=\sum_i y_i(1-x_i)\Pr_y(S-Y_i=k-1),
$$
where $Y_i$ is the $i$th summand under $y$. Then
$$
 L=e^{-D}H,\qquad -\partial_s L=e^{-D}B.
$$
The first equality follows from the likelihood ratio
$e^{-D-s(S-k)}$. For the second, the coordinate derivative of $L$
is the probability under $x$ of exactly $k-1$ successes among the
other summands. Multiply it by $x_i(1-x_i)$ and use the likelihood
ratio on $\{S=k,Y_i=1\}$.

## Uniform probability estimates

Throughout, absolute multiplicative constants are implicit in
$\lesssim$ and $\gtrsim$. For all $y\in\mathcal S$, $s\ge0$,
$$
 p_0\gtrsim (1+V)^{-1/2},\qquad
 H\gtrsim (1+a(s)\sqrt V)^{-1},\qquad B\ge p_0 V/2. \tag{2}
$$
Here and below we use the elementary local normal approximation for
a Bernoulli sum of mean $\mu$ and variance $W\to\infty$,
$$
 \Pr(S=r)=\frac1{\sqrt{2\pi W}}
 \left(e^{-(r-\mu)^2/(2W)}+o(1)\right)
$$
uniformly in integer $r$ and the parameters. Indeed the centered
characteristic function is bounded in modulus by
$\exp(-2W\sin^2(\theta/2))$ and has logarithm
$-W\theta^2/2+O(W|\theta|^3)$ near zero, by Taylor expansion of
each factor with third absolute centered moment at most its variance.
Fourier inversion after scaling by $\sqrt W$ gives the assertion by
Gaussian domination on the rescaled interval.

For $V$ sufficiently large sum the local lower bound for
$0\le j\le\lfloor\sqrt V\rfloor$ with geometric weights to obtain
the first two estimates. For $V$ bounded by a fixed constant $M\ge1$
it suffices to bound $p_0$ below. If $p_0<1/2$, one strict tail has
mass at least $1/4$. The two one-sided first absolute moments agree,
so the opposite tail has mass at least $1/(16M)$ by Cauchy–Schwarz.
Chebyshev then places mass bounded below on each side within a
bounded distance of $k$. Some point on each side has probability
bounded below, and log concavity of the mass function (Newton's
inequalities for the product of linear generating functions) gives
the same at $k$. Finally $B/p_0$ is the conditional expectation of
$\sum_{i:Y_i=1}(1-x_i)$ given $S=k$. For any $k$-set $A$,
$$
 \sum_{i\in A}(1-x_i)\ge\sum_{i\in A}(1-y_i)=\sum_{i\notin A}y_i
 \ge V/2,
$$
where the last bound follows by adding the two equal sums. This proves (2).

When $V\to\infty$ and $a(s)\sqrt V\to\infty$, the more precise forms are
$$
 H\sim\frac1{a(s)\sqrt{2\pi V}},\qquad
 B\sim\frac{\sum_i y_i(1-x_i)}{\sqrt{2\pi V}}. \tag{3}
$$
For $H$, the geometric law of weights $a(s)e^{-sj}$ concentrates
on $j=o(\sqrt V)$ and the local estimate is uniform. For $B$,
omitting any one variable changes the variance by at most $1/4$
and the evaluation point is within one of the new mean.

## Integrating in the loss probability

Give $\mathcal S$ normalized measure, with expectation $\mathbb E_*$.
Its original mass is the density $f_m(k)$ at $k$ of a sum of $m$
independent uniform variables. We will use
$$
 f_m(k)\sim\sqrt{6/(\pi m)},\qquad \sup_x f_m(x)=O(m^{-1/2}).
$$
These follow directly by Fourier inversion of
$(\sin(\theta/2)/(\theta/2))^m$ for the centered sum. Near zero scale by
$\sqrt m$ and use the Taylor expansion with Gaussian domination, giving
the normal density of variance $1/12$ at zero since $k-m/2=O(1)$.
Outside a fixed neighborhood the integral is exponentially small by
square integrability and a strict bound below one on the modulus.

Consequently any block of $r\le\lceil m/2\rceil$ coordinates has joint
density bounded by an absolute constant for large $m$, since its density
is $f_{m-r}(k-\sum_{i\le r}y_i)/f_m(k)$ after relabeling.
By splitting into two halves, the ordinary law of large numbers holds
in slice probability for empirical averages of every integrable
one-variable function, with uniform-distribution limit. In particular
$V/m\to1/6$ and $T/m\to1$ for $T=-\sum_i\log(1-y_i)$. Moreover
$$
 \sup_{m\text{ large}} \mathbb E_* e^{2T/k}<\infty. \tag{4}
$$
Indeed apply Cauchy–Schwarz between the halves and integrate the
exponent $4/k$ on each block using the density bound, at cost at most
a constant times $(1-4/k)^{-\lceil m/2\rceil}$.

The part $s<0$ contributes at most $n(1-c)^{n-1}$ for an absolute
$c>0$, since $L$ decreases and (2) at $s=0$ gives $L(y)\ge c$.
On $s\ge0$, change variables to $z=nL$. The contribution becomes exactly
$$
 \frac{f_m(k)}{n}\int_0^n z(1-z/n)^{n-1}\,
      \mathbb E_*\left[\mathbf1_{z\le nL(y)}
               \frac{V e^{\epsilon s}}{H B}\right]dz, \tag{5}
$$
where $s=s(y,z)$ inverts $nL(x)=z$ on this range. The square of
$e^{-D}$ in the Jacobian has canceled.

Put $R=\log(n/z)$. Then $R=D-\log H\ge D$ and
$$
 \partial_s D=\sum_i(y_i-x_i)
   =a(s)\sum_i\frac{y_i(1-y_i)}{1-a(s)y_i}\ge a(s)V.
$$
Since $a'\le1$, we obtain $D\ge a(s)^2V/2$. By (2),
$$
 \frac V{HB}\lesssim \sqrt{1+V}(1+a(s)\sqrt V)
 \lesssim \sqrt m\left(1+\min(\sqrt m,\sqrt R)\right). \tag{6}
$$
Also $D\ge ks-T$, so $s\le(R+T)/k$.

## Where the inverse lies

Fix $z>0$. Eventually $z\le nL(y)$ for every $y$ on the slice.
All limits in this section are in slice probability.
By (2) and the preceding estimates
$$
 0\le R-D\le O(1)+\log(1+\sqrt{2R}),
$$
so $D\sim\log n$. Along every sequence we may pass to subsequences
on which $\log n/m$ tends to zero, a strictly positive finite limit,
or infinity.

* In the first case $D\ge a(s)^2V/2$ gives $s\to0$. Integrating
  the derivative formula near zero gives $D=(1+O(s))Vs^2/2$,
  so $s\sim\sqrt{12\log n/m}\sim t$.
* In the second case, for each fixed $u>0$ the slice law of large
  numbers gives $D(y,u)/m\to u/2-1+u/(e^u-1)$. By strict increase,
  bracketing the inverse between two fixed values shows that $s$
  and $t$ converge to the same positive finite limit.
* In the last case $D\le ks$ gives $s\to\infty$. The average of
  $\log(1-a(s)y_i)$ tends to $-1$, by squeezing between the averages
  for $s=\infty$ and a fixed large argument and then sending that
  argument to infinity. Now $|\log H|=O(\log m)$ by (2), so
  $s=(\log n+m)/k+o_{\Pr}(1)=t+o_{\Pr}(1)$. Absolute precision
  here matters for odd electorates.

In all cases $a(s)\sim a(t)$, $s-t\to0$, $a(s)\sqrt V\to\infty$,
and
$$
 m^{-1}\sum_i y_i(1-x_i)\sim b(t).
$$
The last assertion follows by the same bracketing, since
$u(1-u)/(1-a(s)u)$ increases with $s$ and is bounded by one.
Using (3) and $V/m\to1/6$ gives
$$
 \frac{V e^{\epsilon s}}{HB}\sim
 M:=\frac{\pi m}{18}\frac{a(t)}{b(t)} e^{\epsilon t}.
$$

## Passing to expectations

Uniformly along these subsequences
$m a(t)\asymp\sqrt m\min(\sqrt m,\sqrt{\log n})$ and
$t\ge(\log n)/k$. Dividing the integrand **inside** the expectation in
(5) by $M$, (6) and $s\le(R+T)/k$ bound it by
$$
 C(1+\sqrt{|\log z|})\max(1,z^{-1/2}) e^{T/k}.
$$
Indeed $R\le\log n+|\log z|$ and $\epsilon/k\le1/2$. Bound (4)
gives uniform integrability at each fixed $z$, so the normalized
expectation tends to one. The same bound in expectation, times
$ze^{-z/2}$, gives an integrable majorant on $(0,\infty)$ after
extension by zero for $z>n$. Dominated convergence therefore gives
(5) asymptotic to $f_m(k)M/n$ since $\int_0^\infty ze^{-z}dz=1$.
This dominates the exponentially small discarded part and yields
(1) along every subsequence of the three types, proving the theorem.

## The winner's vulnerability to a new rival

Condition on existence of a strict winner. Keep the underlying scores
and let $L$ be the conditional probability that an independent new
candidate prevents the incumbent from remaining a strict winner.
The argument gives the distributional refinement
$$
 nL\ \longrightarrow\ \mathrm{Gamma}(2,1)
 \qquad\text{in total variation}.
$$
Indeed, the integrand in (5), including its prefactor, is the
unconditional subdensity in $z$ of having a winner with $s\ge0$.
Divide it by $Q_{m,n}$. The same dominated convergence argument gives
$L^1$ convergence to $ze^{-z}$, and the missing conditional mass tends
to zero. Thus when $\lfloor\lambda n\rfloor$ independent new candidates
are added by the same scoring rule for fixed $\lambda\ge0$, the
incumbent retains strict victory with limiting conditional probability
$(1+\lambda)^{-2}$. This follows by integrating
$(1-z/n)^{\lfloor\lambda n\rfloor}$ on $0\le z\le n$.

The retention probability alone also follows by symmetry. For
$N=n+\lfloor\lambda n\rfloor$ its exact value is
$(n/N)Q_{m,N}/Q_{m,n}$, since a strict winner among the original
candidates after enlargement must already have been the original winner.

## Sources and scope

* [Sauermann](https://arxiv.org/abs/2203.13713) gives the fixed odd
  electorate result and the score representation used here.
  [Berchenko and Liu](https://arxiv.org/abs/2610.03814) treat the Smith
  set at fixed odd electorate size.
* [Pittel, v5, pp. 1–3](https://arxiv.org/pdf/2506.20613v5) asks about
  joint asymptotics and relaxing $m\gg n^4$. Theorem 1.1(b) there claims
  superpolynomial decay of $Q_n$, inconsistent even with the paper's
  own (1.1). Indeed for the standard normal upper tail $G$, on
  $[-h-1/h,-h]$, $h=\sqrt{2\log n}$, one has $G(y)\ge1-1/n$
  and $e^{-y^2}\gtrsim n^{-2}$. Thus the displayed integral with its
  factor $n$ gives $Q_n\gtrsim 1/(n\sqrt{\log n})$, independently of
  our argument. We do not rely on that theorem.
* [Caizergues et al., Future Work](https://arxiv.org/pdf/2505.06028)
  mention growing candidate counts. [Kim and Shin](https://arxiv.org/abs/2610.29904)
  prove monotonicities for odd electorates, which already imply
  qualitative convergence to zero by comparison with three voters.
  This also extends to even electorates since adding one voter to an even
  electorate preserves every strict win. Our result concerns the relative asymptotic and covers
  both parities with strict comparisons. It does not treat the
  probability of a weak winner for even electorates.
* Topic and title searches on arXiv, OpenAlex, Crossref, Zenodo and
  GitHub repositories, and checks of Kiwi's ranking and research index
  and the solved-conjectures index, did not identify this joint
  equivalent. Searches are incomplete, particularly for unindexed work.
  No priority claim is made for the iterated Gaussian limit.

The optional command `python3 results/analysis-probability-and-optimization/r076-condorcet-winner-probability/check.py` checks the
Jacobian, loss, slope and applicable lower bound on $B$ at 1,000
rational inputs with 3 through 12 voters. No part of the proof relies
on these finite checks.
