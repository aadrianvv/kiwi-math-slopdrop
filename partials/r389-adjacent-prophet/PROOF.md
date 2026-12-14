# Adjacent horizons in the multi-choice i.i.d. prophet problem

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

The final inequality uses a reproducible
integer supersolution certificate in [check.py](check.py).

Let $\gamma_{k,n}$ be the infimum, over nonnegative i.i.d. rewards of finite
positive mean, of optimal online expected sum with at most $k$ irrevocable choices
divided by the expected sum of the largest $k$ among $n$ rewards. The distribution
is known and may depend on $n$.

**Theorem.** For each $k\in\{2,3,\ldots,10\}$,
$$
\liminf_{n\to\infty} n^2(\gamma_{k,n}-\gamma_{k,n+1})\ \ge\ 1/100.
$$
In particular the tight ratios decrease strictly at all sufficiently large
adjacent horizons. No claim is made about all finite horizons or all capacities.

### Background and scope

* The related question whether the infimum over horizons equals the long-horizon
  limit appears explicitly in Jiang, Ma and Zhang,
  [arXiv:2205.00588v4](https://arxiv.org/pdf/2205.00588v4), §1.2 (November 2024).
  Their occupancy/coverage formulation underlies the argument below.
* The stronger adjacent-horizon monotonicity question is recorded as
  [ORdős 058](https://github.com/ordos-problems/ordos-problems.github.io/blob/3725a069dd8646288b92a6d29604a254f77c74fc/problems/kunit-prophet-iid-monotonicity-in-T.html#L317-L330), contributed by Will Ma.
* Fang's [November 2026 manuscript](https://hexagonmath.org/pdf/2612.00548v1),
  Theorem 1 and the remarks following it, claims strict separation from the
  limit at **every** finite two-choice horizon, and a sharp first-order
  expansion. It explicitly leaves adjacent monotonicity open. An expansion
  with a remainder $o(1/n)$ alone does not control differences on the
  $1/n^2$ scale. We use the finite contact and largest-tangent ideas of
  Fang §§2–3, rederiving what is needed below. Our proof does not require
  the limiting extremizer theory or any numerical value of the limiting ratio.

The new steps are a one-draw chord comparison, a conversion of its weighted
first variation into a compensated score with controlled occupation moments,
and certified bounded-capacity estimates for that score.

## 1. The finite saddle and its contacts

Throughout $2\le k\le 10$ is fixed, $n>k$, and $\gamma=\gamma_{k,n}$. Write
$$
 C(p)=C_n(p)=E\min(\operatorname{Bin}(n,p),k),\quad
 B(p)=\Pr(\operatorname{Bin}(n-1,p)<k),\quad
 b(p)=\Pr(\operatorname{Bin}(n-1,p)=k-1).
$$
Then $C'=nB$, and $C=npB+k\Pr(\operatorname{Bin}(n,p)>k)$.
The ratio satisfies $0<\gamma<1$, and $1-\gamma\gtrsim 1/n$.
Indeed taking the first $k$ gives a positive lower bound. For an upper
example use probabilities $1/n$ each at 1 and 2, the rest at 0. On seeing
1 first, either accepting and then seeing at least $k$ twos, or rejecting
and then seeing all zeros, incurs regret at least one. Both future events
have probabilities bounded below for large $n$ and the prophet obtains at
most $2k$.

We use generalized laws given by a bounded nonnegative mark $X$ and a
per-draw drift $D\ge0$. Set
$$
 p(y)=\Pr(X>y),\qquad
 G(a)=D+\int_a^\infty p(y)\,dy,\qquad \mu=G(0).
$$
The prophet gets $P=nD+\int_0^\infty C(p(y))\,dy$, and the optimal online
values with $t$ draws and $j$ slots satisfy
$$
 V_{t+1,j}=V_{t,j}+G(d_{t,j}),\qquad d_{t,j}=V_{t,j}-V_{t,j-1},
 \qquad V_{0,j}=V_{t,0}=0.
$$
These formulas and the lower bound $\gamma$ on the ratio follow by
replacing a draw independently by $L$ with probability $D/L$ and taking
$L\to\infty$. Positive-slot marginals are nonnegative, nonincreasing in
$j$, and nondecreasing in $t$: the update of $d_j$ is
$d_j+G(d_j)-G(d_{j-1})$ with $G(d_0)=0$; the map is coordinatewise
monotone since $G$ is decreasing and 1-Lipschitz, and preserves the
ordering by comparing adjacent coordinates.

A generalized law attains the infimum with $P=1$ and $D>0$. To see this,
cap any ordinary law at $c=V_{n-1,1}$, moving mean excess above $c$ to
$D$. All the thresholds used for $n$ draws are at most $c$, so the
online value is unchanged, whereas the prophet weakly improves, since
$C(p)\le np$. After normalization both the cap and drift are at most
one. Weak compactness of the bounded laws and convergence of the drifts
give attainment: stop-loss fields converge uniformly on bounded intervals
and the bounded tail integrals converge by dominated convergence. A bounded
ordinary nonconstant optimizer would be strictly improved by the same
capping argument: $c$ is strictly less than the essential supremum, by
comparison to the maximum of $n-1$ draws, and $C(p)<np$ for $p>0$.
Constants cannot attain $\gamma$ either.

Use tail quantiles uniform on $(0,1)$, randomizing within atoms. At a state
with $t$ subsequent offers and $j>0$ slots take below a cutoff $q_{t,j}$.
Let $w_{t,j}$ denote the probability of reaching the state; no slot-zero
states are included in vectors. Initially $w_{n-1}=e_k^{\mathsf T}$.
For a vector $r$, write
$$
 (A(r)f)_j=f_j-r_j(f_j-f_{j-1}),\qquad f_0=0.
$$
The flow gives $w_{t-1}=w_t A(q_t)$, where $w_{-1}$ refers to the end.
Initially require forced fill ($q_{t,j}=1$ for $j\ge t+1$), which does not
restrict the optimum for any ordinary law. Some such policy has
$$
 W(p)=\sum_{t,j} w_{t,j}\min(q_{t,j},p)\ \ge\ \gamma C(p)
 \qquad(0\le p\le1).
$$
Indeed in the variables $(w,wq)$ the feasible set is a compact convex
polytope and $W$ is concave. Failure for a finite list of $p$'s would, by
separating the downward closure of the achievable vectors from the target,
give nonnegative weights yielding a violation for the single ordinary
reward whose decreasing quantile is the corresponding weighted sum of
indicators of initial intervals of lengths $p$. Its optimum is attainable
by quantile cutoffs by the Bellman recursion. Compactness now gives all
$p$ at once.

For an attaining generalized law, use this universal policy on the rare-mark
approximations. Its limiting reward is
$D W'_+(0)+\int W(p(y))\,dy$, hence equals $\gamma P$. Thus
$W'_+(0)=n\gamma$, and $W=\gamma C$ at every positive tail value by right
continuity. Since $C$ is strictly concave on $(0,1)$, each linear piece
has at most one interior contact, and downward kinks cannot be contacts.
Also $W(1)=k>\gamma k$. The ordinary mark therefore has finite support,
$p_*=\Pr(X>0)<1$, and $p_*>0$ since drift alone gives ratio one.
At every positive-occupation state with $d_{t,j}>0$,
$$
 p(d_{t,j})\le q_{t,j}\le p(d_{t,j}-).
$$
Otherwise the policy accepts or rejects an interval of marks strictly on
the wrong side of the limiting threshold; its positive local regret
persists on the rare-mark approximations, impossible by telescoping the
Bellman regrets.

In fact $d_{t,j}=0$ exactly for $t<j$: use induction in the update,
noting that $G(0)>G(a)$ for every $a>0$, and that the first marginal
increases strictly by the drift. Thus all zero thresholds are forced. At the largest contact $p_*$,
positive-occupation cutoffs above it are exactly forced cutoffs and none
equal it. If their total occupancy is $F$, tangency gives
$F=\gamma nB(p_*)$ and $k-(1-p_*)F=\gamma C(p_*)$. Substitution yields
$$
 \gamma(n-k)\Pr(\operatorname{Bin}(n,p_*)<k)=k(1-\gamma).
 \tag{1}
$$
In particular $p_*=O(\log n/n)$ by the elementary binomial tail and
$1-\gamma\gtrsim 1/n$.

From now on replace every forced cutoff by $p_*$, recomputing occupancies,
and choose compatible subgradients at unreachable positive thresholds.
This does not change $W$ on $[0,p_*]$: on reaching forced fill the number
of slots stays sufficient for every remaining draw regardless of which
are actually accepted. There are no newly reachable positive thresholds.

Here is a small point concerning zero cutoffs. If $a$ is the largest
ordinary mark, $d_{t,j}<a$ for $j\ge2$ at every finite $t$ by induction:
$G(d_{t,j})-G(d_{t,j-1})\le p_*(a-d_{t,j})$ when $d_{t,j}<a$.
Also $d_{n-k,1}\le a$. Indeed, if not, extend the ordinary tail by
$\varepsilon$ on $[a,d_{n-k,1})$, and decrease $D$ by
$\varepsilon(d_{n-k,1}-a)$. This is feasible for small $\varepsilon$.
The field stays unchanged below $a$ and decreases at every argument
above $a$. By monotonicity of the Bellman update in continuation
values, the new values do not increase. In particular $V_{n-k+1,1}$
drops by at least $\varepsilon(d_{n-k,1}-a)$ by evaluating the new
update at the old continuation. This passes a fixed positive fraction
to $V_{n,k}$: iterate through the preceding $k-1$ draws, using that
at each of their states with $j\ge2$ the threshold is strictly below $a$.
Hence a fixed positive mass of marks at $a$ stays on the accepting branch
for small perturbations. Equivalently, at each update first evaluate the
new field on the old continuations (a weak decrease) and then use the
smaller continuations: the loss on the branch accepting $a$ is at least
the mass there times the preceding one-fewer-slot loss.
The prophet loses only $O(\varepsilon^{k+1})$ since
$n\varepsilon-C(\varepsilon)=O(\varepsilon^{k+1})$, a contradiction.
Since $d_{t,1}$ increases strictly, at most one occupied state can have
cutoff zero (the first possible one-slot state).
Consequently the following moment bounds hold, with summation over all
$t=0,\ldots,n-1$ and positive slots:
$$
 \sum w=n\gamma+O(1),\qquad \sum wq=\gamma C(p_*),
 \qquad \sum wq^2\le \gamma k(k+1)/(n+1).
 \tag{2}
$$
For the last, $\sum w(q-v)_+=W(p_*)-W(v)\le\gamma(k-C(v))$
for $0\le v\le p_*$, and the left side is zero above $p_*$.
Integrate using $\int_0^1\Pr(\operatorname{Bin}(n,v)=i)\,dv=1/(n+1)$.
The expected number of unspent slots at the end is
$$
 L=k-\gamma C(p_*)=k(1-\gamma)+O(1/n)
 \tag{3}
$$
by (1).


## 2. First variation and its unweighted identity

Use $z_{t,j}=G(d_{t,j})/\mu$ and $g_{t,j}=z_{t,j}-z_{t,j-1}$
with $z_{t,0}=0$. Then $0\le z_{t,j},g_{t,j}\le1$,
$d_{t+1,j}=d_{t,j}+\mu g_{t,j}$ and
$$
 z_{t+1}=A(s_t)z_t,\qquad q_{t+1,j}\le s_{t,j}\le q_{t,j}\le p_*,
 \tag{4}
$$
where $s$ is the secant rate of $-G$ between successive marginal
values, taking $p_*$ on the initial flat steps. Indeed $g_{t,1}\ge D/\mu>0$;
for $j\ge2$ we have $g_{j-1,j}>0$ and
$$
 g_{t+1,j}=(1-s_{t,j})g_{t,j}+s_{t,j-1}g_{t,j-1}>0
 \quad(t\ge j-1).
$$
Here and below take compatible subgradients wherever needed, including
$t=n$. In particular $\sum_{t,j}(q_{t,j}-s_{t,j})\le k p_*$.

Put
$$
 R_t=\sum_j w_{t,j}q_{t,j}g_{t,j},\qquad
 I=\mu^{-1}\int_0^\infty p(y)^2 b(p(y))\,dy .
$$
We will use $nI=O(1)$, by boundedness of $np\, b(p)$ for fixed $k$
and $\int p\le\mu$. We claim
$$
 \sum_t R_t=L+\gamma n I+o(1).
 \tag{5}
$$

To see this, let $Z_t=w_t z_{t+1}$ for $-1\le t\le n-1$. From (4)
$$
 Z_t-Z_{t-1}=\sum_j w_{t,j}(q_{t,j}-s_{t,j})g_{t,j}.
$$
Their total variation is $O(p_*)$. Also
$w_t z_t=Z_{t-1}+R_t$ with $\sum_t R_t\le k$, so
$n^{-1}\sum_t w_t z_t=Z_{n-1}+o(1)$. Inserting the diagonal
matrix $J=\operatorname{diag}(1,\ldots,k)$ gives
$$
 w_tJz_{t+1}-w_{t-1}Jz_t
 =\sum_j w_{t,j}\big[q_{t,j}z_{t,j-1}
      +j(q_{t,j}-s_{t,j})g_{t,j}\big].
$$
Hence $\sum wq z_{t,j-1}=kZ_{n-1}-L+o(1)$, since $z_0$ is all ones.

For almost every ordinary level $0<y<a$, write $p=p(y)$ and
$S=\{(t,j):d_{t,j}<y\}$. At this contact the left slope of $W$
gives $\sum_S w=\gamma n B(p)$, since the cutoffs for these states
are at least $p$, those at other occupied states strictly smaller
(the only possible contact cutoff is $p_*$ at a replaced forced state).
Subtracting the lower cutoffs from $W(p_*)$ gives
$$
 \sum_S wq=\gamma[C(p_*)-C(p)+npB(p)]
 =\gamma[C(p_*)-k]+\tfrac{k}{n}\sum_S w+\gamma(n-k)p b(p).
$$
The last equality uses
$k-C(p)+npB(p)=kB(p)+(n-k)p b(p)$.
Integrate against $p(y)\,dy/\mu$ and add the drift contribution
$D/\mu$ with all states in $S$, using (2) at zero. This yields
$$
 \sum wq z_{t,j}=\gamma[C(p_*)-k]
  +\tfrac{k}{n}\sum_t w_t z_t+\gamma(n-k)I+O(1/n).
$$
Subtract the cross term and use (1) to obtain (5).

## 3. A chord comparison at a single extra draw

In the $(n+1)$-draw problem replace the tail $p$ and drift $D$ by
$\delta p$ and $\delta D$, where $\delta=n/(n+1)$. This is a legal
generalized law. Denote its values by $\widetilde V,\widetilde P$.
Then
$$
 P-\widetilde P=\mu\big(\tfrac12 I+o(1/n)\big).
 \tag{6}
$$
Indeed interpolate the $n$ success probabilities as
$p_u=p(1-u/(n+1))$ and the last as $\delta p u$, $0\le u\le1$.
Differentiating the expected capped count, the derivative is
$-\delta p^2(1-u)b(p_u)$. Uniformly at $0<p\le p_*$,
$b(p_u)/b(p)=1+O(\log n/n)$ by the binomial formula. Integrate
and note that the total drift is unchanged.

For the online comparison let $v(r)$ interpolate linearly the vectors
$V_t$ at $r=t$ on $[0,n]$, and let $T_\delta$ be the one-step
Bellman map with field $\delta G$. For $m=1,\ldots,n$,
$$
 v((m+1)\delta)-T_\delta v(m\delta)
 \ \ge\ \frac{m\mu}{(n+1)^2}(z_{m-1}-z_m).
 \tag{7}
$$
In fact $m\delta$ is $m/(n+1)$ short of $m$. The interpolated
increment equals $\mu[m z_{m-1}+(n-m)z_m]/(n+1)$, whereas the
Bellman increment is at most
$\delta\mu[m z_{m-1}+(n+1-m)z_m]/(n+1)$ by convexity of $G$.
At $m=0$ there is equality of the actual and interpolated increments.

We justify the propagation of (7) carefully because the optimizing laws
can have atoms exactly at Bellman thresholds. Let $r_{m,j}$ be a secant
rate of $-G$ between the $j$th marginals of $v(m\delta)$ and
$\widetilde V_m$, using a subgradient at equality. The difference of the two
updates is exactly $A(\delta r_m)$ times the difference of the two vectors.
We show
$$
 \sum_{m=1}^n\sum_j |\delta r_{m,j}-q_{m-1,j}|=o(1).
 \tag{8}
$$

Write $\widetilde d$ for the new marginals and
$e_{m,j}=(d_{m,j}-\widetilde d_{m,j})/\mu\ge0$, by monotonicity of
the marginal update in its input and in the multiplier of $G$ on
ordered marginals. For the secant rates $a_{m,j}$ of $-G$ between
these two marginals, $a_{m,j}\ge s_{m,j}$ by convexity of $G$,
and with $h=1/(n+1)$,
$$
 e_{m+1,j}=(1-\delta a_{m,j})e_{m,j}
   +\delta a_{m,j-1} e_{m,j-1}+h g_{m,j},
 \tag{9}
$$
with missing terms zero. On any time interval in $0,\ldots,n-1$,
$$
 \prod(1-\delta a_{t,j})
 \le\prod(1-s_{t,j})\exp(nh p_* /(1-p_*))
 \le 2\prod(1-s_{t,j})
$$
for large $n$. In particular, in solving (9) through time $m$, the
contribution from all $h g_{t,j}$ is at most $3mh\, g_{m,j}$, using
$g_{t+1,j}\ge(1-s_{t,j})g_{t,j}$ and $p_*=o(1)$.
For each fixed $j$,
$$
 g_{t+1,j}/g_{t,j}\longrightarrow1
 \quad\text{as }n,t\to\infty,\quad t<n.
 \tag{9a}
$$
For $j=1$ this follows from (4). In general the lower bound is
$1-p_*$. For the upper bound put $H_i=s_{i,j-1}g_{i,j-1}$.
For every fixed integer $R$, the last $R$ terms feeding $g_{t,j}$
contribute at least
$R(1-p_*)^R(1-o(1))H_t$: the secants $s_{i,j-1}$ are nonincreasing
and the induction hypothesis at $j-1$ applies over that fixed window.
Since $g_{t+1,j}\le g_{t,j}+H_t$, first taking limits and then sending
$R$ to infinity proves (9a).

We prove inductively that for constants independent of $n$,
$e_{m,j}\le C_j g_{m,j}$ and
$\widetilde d_{m,j}\ge d_{\max(0,m-r_j),j}$, $m\le n$, for large $n$.
The first bound implies the second: take an integer window longer than
$2C_j$ and sum the marginal increments there using (9a). Enlarge $r_j$
if necessary so it covers the bounded initial segment where the window
estimate need not hold. This use of (9a) is uniform for all sufficiently
large $t,n$, by the sequential criterion.
The first bound for $j=1$ follows already from the estimate on the
$h g$ terms. For $j>1$ write $r=r_{j-1}$. The second bound for the
previous slot count gives
$$
 a_{t,j-1}e_{t,j-1}
 \le\sum_{\ell=\max(0,t-r)}^{t-1}s_{\ell,j-1}g_{\ell,j-1},
$$
by telescoping the field difference. Each such term, propagated in
(9) to $e_{m,j}$, can appear at most $r$ times; compared with its
weight in
$$
 g_{m,j}=\sum_{\ell=0}^{m-1}s_{\ell,j-1}g_{\ell,j-1}
                        \prod_{i=\ell+1}^{m-1}(1-s_{i,j}),
$$
its multiplier is bounded by $2(1-p_*)^{-r}$. This gives the first
bound and completes the induction.

The interpolated marginals lie between $d_{m-1,j}$ and $d_{m,j}$.
For $m>r_j+k+1$ the secants $r_{m,j}$ therefore lie between
$q_{m+1,j}$ and $q_{m-r_j-1,j}$ (take zero as the lower bound at $m=n$).
The cutoff sequences are nonincreasing, so telescoping proves (8);
the bounded initial segment costs $O(p_*)$, as does the factor $\delta$.

The row vectors propagating the error in (7) to the final $k$th component
are therefore uniformly $o(1)$ apart in $\ell^1$ from $w_{m-1}$:
telescope the products of substochastic matrices using (8). Since
$z_{m-1,j}-z_{m,j}=s_{m-1,j}g_{m-1,j}$, whose sum over $m,j$ is at
most $k$, and $s$ can be replaced by $q$ at total cost $O(p_*)$, (7)
gives
$$
 V_{n,k}-\widetilde V_{n+1,k}
 \ge \frac{\mu}{n}
 \left[\sum_{t=0}^{n-1}\frac{t+1}{n}R_t-o(1)\right].
 \tag{10}
$$


## 4. A score bound and the conclusion

The following deterministic certificate is proved in §5. Time $r$ runs
**backwards**, from 1 down to 0. Put
$$
 f(r)=1-2r,\qquad g(u)= \frac{u^2-k(k+1)}{b_*}-\frac{\ell_*}{128}(u-k).
$$
The positive integers $b_*,\ell_*$ are given for each $k$ in §5.
There are globally Lipschitz functions $F_1,\ldots,F_k$ on $[0,1]\times\mathbb R$,
piecewise bilinear on a rectangular grid, such that with $F_0=0$,
$$
 \begin{aligned}
 F_j(0,c)&\ge c-j,\qquad F_k(1,0)<-1/50,\\
 \partial_r F_j(r,c)&\ge
 u\big[f(r)\partial_c F_j(r,c)+F_{j-1}(r,c-f(r))-F_j(r,c)\big]-g(u)
 \qquad (u\ge0).
 \end{aligned}
 \tag{11}
$$
The differential inequality holds on the interiors of all pieces and
by one-sided limits from each piece.

Run the modified cutoff policy of §1, with initial inventory $k$ and
initial score zero. At each active step with $t$ subsequent draws set
$r=(t+1)/n$, $q=q_{t,j}$ and add $f(r)(q-\xi)$ to the score, where
$\xi$ is the indicator of acceptance. Decrease inventory by $\xi$.
Freeze after exhaustion. Write $C_{\rm end}$ for the final score,
$J_{\rm end}$ for final inventory and $Y=1_{\{J_{\rm end}>0\}}$.
Applying (11) one step at a time gives
$$
 E[Y C_{\rm end}]-L
 \le F_k(1,0)+\frac1n\sum w g(nq)+o(1)
 \le -1/50+o(1).
 \tag{12}
$$
Here the penalty is $o(1)$ from above by (2) and (1), by our centering of $g$.
For the one-step estimate let $a=1/n,\ u=nq$. Follow first the no-jump
segment $(r-v,c+v f(r)u)$ for $0\le v\le a$, then apply the jump
$(-f(r),-1)$ in score and inventory with probability $au$. On the
segment use (11) and the chain rule piecewise. The discrepancy from using
$f(r)$ rather than $f(r-v)$ in the drift costs $O(a^2u)$. The jump term
in (11) cancels the expected end jump up to $O(a^2u(1+u))$ by uniform
Lipschitz continuity. A segment along a grid edge is covered by the
one-sided bounds. These errors sum to $o(1)$ by (2).

For comparison with (10), let $\widehat z_{t,j}$ be the probability of
finishing with a slot left when starting with $t$ draws and $j$ slots under
the policy. Thus $\widehat z_0=z_0$ and
$\widehat z_{t+1}=A(q_t)\widehat z_t$. By (4) these probabilities are
uniformly $O(p_*)$ from $z_{t,j}$. Conditioning on each step shows
$$
 E[Y C_{\rm end}]
 =\sum_{t,j}f((t+1)/n)w_{t,j}q_{t,j}(1-q_{t,j})
    (\widehat z_{t,j}-\widehat z_{t,j-1})
 =\sum_t f((t+1)/n) R_t+o(1),
$$
using $\sum w q\le k$. Equations (5) and (12) now give
$$
 2\sum_t \frac{t+1}{n}R_t
   =\sum_t R_t-E[Y C_{\rm end}]+o(1)
   \ge \gamma n I+1/50-o(1).
$$
Combining (6) and (10), and recalling that $V_{n,k}=\gamma P$, we obtain
$$
 \gamma\widetilde P-\widetilde V_{n+1,k}
 \ge \frac{\mu}{n}(1/100-o(1)).
$$
Since $\widetilde P\le n\mu$ and the thinned generalized law can be
approximated by ordinary i.i.d. laws, the theorem follows.

## 5. Supersolution certificate

All numerical details here are part of a finite integer verification, not
a floating-point fit. Run **python3 check.py** with NumPy and assertions
enabled. We specify the verification and its implication for every real
$r,c,u$.

Write $M=64,\ S=2^{23}$, with $N=4096$ for $2\le k\le7$ and
$N=8192$ for $8\le k\le10$. The checker uses the following parameters;
the last column gives the final upper-bound numerator over $NS^2$.

| $k$ | $b_*$ | $\ell_*$ | numerator |
|---:|---:|---:|---:|
| 2 | 8 | 32 | -15695650089831308 |
| 3 | 10 | 45 | -12828729819196201 |
| 4 | 12 | 52 | -10787084872597659 |
| 5 | 14 | 56 | -9073773867111350 |
| 6 | 15 | 64 | -7821521383975261 |
| 7 | 16 | 70 | -6543282154933844 |
| 8 | 17 | 79 | -16778436988458781 |
| 9 | 18 | 84 | -14845276443422848 |
| 10 | 19 | 90 | -12676206117507811 |

On time nodes $i/N$ and score nodes $x_a=-4+a/M$ for $0\le a\le8M$,
let $V_{i,j,a}$ denote the integers constructed by the checker. The
uncorrected function $U_j$ interpolates $V/S$ bilinearly; extend in score
by slope zero on the left and slope one on the right. Put $U_0=0$.
The initial nodes give $U_j(0,c)=\max(c,-4)-j$. Every time row is
nondecreasing and 1-Lipschitz in score, verified directly.

The quantity to dominate after taking the supremum over $u\ge0$ in (11)
is
$$
 H(d)=-g(0)+\frac{b_*}4(d_+)^2,\qquad
 d=f(r)\partial_c U_j+U_{j-1}(r,c-f(r))-U_j(r,c)+\ell_*/128.
$$
At a node let $D_{i,j,a}$ be the ceiling of $S d$ using the worse of
both adjacent slopes (including the outer slopes). The routine
**node** computes this ceiling directly, with the shifted score
evaluated by exact linear interpolation. Its integer argument for score
interpolation is $aN-(N-2i)M$, clipped on the left; the final term
accounts for the right-hand slope. Define the integer upper estimate
$$
 H^+(z)=\lceil -S^2g(0)\rceil+\lceil b_*(z_+)^2/4\rceil
 \ \ge\ S^2 H(z/S).
$$

For clarity, the integer grid is generated as follows. To each entry
of a row add
$\lceil H^+(D_{i,j,a})/(NS)\rceil$.
In each new row take first the running maximum from the left and then,
after subtracting $a S/M$, take the running minimum from the left and
add $a S/M$ back. This merely specifies the witness. The checker evaluates
the actual resulting increments, not the proposed ones.

Let $G_i$ be the largest downward jump of spatial slope of any
$U_j(i/N,\cdot)$, or zero if there is none. The returned integer
**gap** equals $\lceil SG_i/(4M)\rceil$.
For every time cell $i$ set
$$
 \epsilon_i = \left\lceil\frac{S\max(G_i,G_{i+1})}{4M}\right\rceil+
              \left\lceil\frac{2S}{N}\right\rceil,\quad
 E_i=\max_{j,a}
 \left[
 \frac{H^+(\max(D_{i,j,a},D_{i+1,j,a})+\epsilon_i)}{S^2}
 -\frac{N}{S}(V_{i+1,j,a}-V_{i,j,a})
 \right]_+ .
$$
Then everywhere on that cell
$\partial_r U_j+E_i\ge H(d)$. Here are the interpolation details.

* At a fixed score node, use the slope from the chosen score interval.
  The derivative in score interpolates linearly in time. Multiplying it by
  $f$ instead of interpolating the two products costs at most $1/(2N)$:
  the endpoint differences are at most 1 in slope and $2/N$ in $f$, and
  $\theta(1-\theta)\le1/4$. The shifted predecessor is linear in time
  at fixed score; interpolating the two shifted endpoints instead costs at
  most $1/N$ by score Lipschitz continuity. The unshifted value is linear.
* At fixed time inside a score interval, the slope is constant and the
  unshifted value affine. After translating this interval by $-f(r)$,
  the predecessor has at most one interior breakpoint. Its height above
  the chord is at most $\max(G_i,G_{i+1})/(4M)$: a possible downward
  slope jump is at most this maximum before division by $4M$, and
  the two leg lengths have product at most $1/(4M^2)$. Thus $d$ is
  bounded above by the spatial interpolation of the two nodewise
  upper bounds used in $E_i$. Convexity and monotonicity of $H$ and
  the affine interpolation of the time derivative prove the claim.
* On either exterior score ray $d$ is no greater than at its boundary
  using the exterior slope: on the left use monotonicity of the predecessor,
  and on the right its slope bound one. The time derivative is constant
  along the ray.

For all positive inventories add to $U_j$ the same continuous time-only
correction starting at zero with slope $E_i$ on cell $i$. This yields
$F_j$: the correction increases the time derivative and does not increase
$d$, as the predecessor receives the same correction or none.
The checker obtains the numerators in the table, namely
$NS V_{N,k,4M}+S^2\sum_i E_i$, and directly checks
$F_k(1,0)<-1/50$ in each case.

For exactness of the array arithmetic, the row and slope checks bound the
input values by $32S$ in absolute value and slopes in units of $1/S$
by $S$. Hence the linear combinations in **node** are bounded in
absolute value by $80NS$; the checked positive parts in the quadratic
calculation are at most $29S$ including rounding allowance. The integer
squares, updates and residual differences fit signed 64-bit arithmetic:
$20000 S^2<2^{63}$, the largest pre-division product in $H^+$ is at
most $19(29S)^2$, and $|H^+|\le4100 S^2$ on these inputs.
Before projection the magnitude of each increment is at most $4100 S/N$
rounded up; this also bounds it after projection because both running
operations are monotone, commute with constant shifts and preserve the
old admissible row (subtract and add back the grid for the second).
The correction accumulator and final products are Python integers.
