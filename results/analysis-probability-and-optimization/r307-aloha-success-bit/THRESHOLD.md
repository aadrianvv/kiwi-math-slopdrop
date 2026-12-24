# The rate threshold for a family of double-randomization protocols

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r307.md)

Proposed proof. The review is internal, not peer review or formal verification.

Companion to the [deterministic protocol](PROOF.md) and [class A₃ counterexample](A3.md).

## 1. Statement

[Foss, Hajek and Turlikov (2016), §4, Conjecture 1](https://hajek.ece.illinois.edu/Papers/FossTurlikovHajek15.pdf#page=9), [preprint](https://arxiv.org/abs/1304.7626), consider class $A_2$. With $n$ messages and estimate $s\ge1$, an independent fair bit $I$ chooses the common attempt probability $\beta/s$ if $I=0$ and $1/s$ if $I=1$. Here $0<\beta<1$. Every message attempts independently given the probability; $J$ is the indicator that exactly one attempts. With iid arrivals $\xi$ independent of transmission randomness the next state is
$$
n'=n+\xi-J,\qquad
s'=\begin{cases}
s+C,& J=0,\\
s+h(s),&J=1,\ I=0,\\
\max(1,s-h(s)),&J=1,\ I=1.
\end{cases}
$$

For any $C>0$ choose an integer $M\ge C+3$. Let $k$ interpolate the integer values $\lfloor j^{1/4}\rfloor$ linearly between consecutive integers $j\ge1$. Use
$$
h(s)=\min\{s-1,\max(M-1,k(s))\}.
\tag{1}
$$
This is $s-1$ on $[1,M]$, and $h(s)=s^{1/4}+O(1)$ as $s\to\infty$. It is nondecreasing and 1-Lipschitz, so both $h$ and $s-h(s)$ increase weakly to infinity; also $h(1)=0$ and $h(s)/s\to0$. Thus $h\in\mathcal H$ in the authors' notation. For integral $C$ it preserves integer estimates, as in their Remark 1. We also treat real $C$ and real estimates.

**Theorem.** With Poisson arrivals of rate $\lambda>0$, set
$$
r=\frac{-\log\beta}{1-\beta},\qquad \lambda_*=r e^{-r}.
$$
The rule (1) is Harris-ergodic for $\lambda\le\lambda_*$ and transient for $\lambda>\lambda_*$. In fact above the threshold $\liminf_{t\to\infty}N_t/t>0$ almost surely from every initial state. For $\lambda<\lambda_*$ the stability conclusion holds also for arbitrary nonnegative integer iid arrivals with that finite positive mean.

Consequently, for each $\lambda_0\in(0,e^{-1})$ the stability part of Conjecture 1 holds for positive input rates: $\lambda_*(\beta)$ increases continuously from $0$ to $1/e$ as $\beta$ runs from 0 to 1 (since $r>1$ decreases from infinity to 1). Choose the cutoff by $\lambda_*(\beta_2)=\lambda_0$. But the converse with **either** $\beta<\beta_2$ **or** $\lambda>\lambda_0$ as printed cannot be true, for any choice of constants. Every positive $\beta$ in $(0,1)$ has some positive stable rates under (1), and for $\beta$ close enough to 1 some of those rates exceed $\lambda_0$. The exact threshold theorem is for (1), not an assertion about every $h\in\mathcal H$.

These statements concern the $(N,S)$ chain in §4, with stability and transience as in Definitions 2–3 of the source. For general $\beta$ one may not be able to recover $s$ and $I$ from $p$ alone. For integer $C$ and integer starts, irrational $\beta$ gives disjoint probability ranges across the two choices, so the previous probability, success bit and a fresh independent common bit suffice. Such $\beta$ are available on either side of every proposed cutoff. More generally, from a fixed starting estimate and real $C$, the set of estimates reachable by finitely many of the three updates is countable and independent of $\beta$ if all formal update sequences are allowed. Avoiding ratios of pairs in that set gives the same disjointness for that start.

## 2. Drift functions

Put $z=n/s$, $q(z)=ze^{-z}$,
$$
Q(z)=\tfrac12(q(\beta z)+q(z)),\qquad D(z)=\tfrac12(q(\beta z)-q(z)).
$$
The difference $D$ has the sign of $z-r$ for $z>0$. At $r$,
$$
Q(r)=\lambda_*,\quad D'(r)=\lambda_*(1-\beta)/2>0,\quad
Q'(r)=\lambda_*\left(1/r-(1+\beta)/2\right)<0.
\tag{2}
$$
Indeed $r$ is the mean of $1/u$ for $u$ uniform on $(\beta,1)$, strictly larger than the reciprocal mean of $u$.

Write $\Delta$ for a one-step change and condition all drifts on the current state. As $s\to\infty$, uniformly in $n$,
$$
\mathbb E\Delta n=\lambda-Q(z)+O(1/s),\qquad
\mathbb E\Delta s=C(1-Q(z))+h(s)D(z)+O((1+h(s))/s).
\tag{3}
$$
For $p\le1/2$, the probability $np(1-p)^{n-1}$ of a success differs from $q(np)$ by at most $Kp$, uniformly in $n$, by expanding $\log(1-p)$ and bounding $(np)(1+np)e^{-np}$. This proves (3). For bounded $s$ and $n\to\infty$ the exact success probabilities vanish uniformly on each bounded $s$-range.

We use smooth homogeneous functions $s f(z)$ with bounded gradient $(f'(z),g(z))$, $g=f-zf'$, and Hessian bounded by a constant times $(n+s)^{-1}$, allowing matching first derivatives across a single ray. Their expected increment equals
$$
f'(z)\mathbb E\Delta n+g(z)\mathbb E\Delta s+
O((1+h(s)^2)/(n+s))
\tag{4}
$$
for Poisson input. Indeed the state norm $n+s$ can decrease by at most $1+h(s)=o(n+s)$ and the squared increment has expectation $O(1+h(s)^2)$. With only finite first moment the error is $o(1)$: bound the remainder from $\xi+1$ by a constant times $(\xi+1)\min(1,(\xi+1)/(n+s))$, using the Lipschitz bound on large jumps, and use dominated convergence. The stated derivative bounds below follow directly by homogeneity and bounded first and second derivatives on the nonnegative unit simplex on each side.

## 3. Stability, including equality

Choose positive $c_-,c_+$ and use
$$
f(z)=z+\frac{|z-r|^3}{(z+c)^2},\qquad
c=c_-\text{ for }z\le r,\quad c=c_+\text{ for }z\ge r.
$$
This has $f'(r)=1$, $g(r)=0$, and $g'(z)=-z f''(z)<0$ for $z>0$ away from $r$. Indeed $f''(z)=6|z-r|(r+c)^2/(z+c)^4$ on both sides. In particular $g(z)$ has sign opposite to $z-r$ and magnitude comparable to $(z-r)^2$ near the ray. This quadratic vanishing is important at equality. At the ends,
$$
f'(0)=1-3r^2/c_-^2-2r^3/c_-^3,\quad g(0)=r^3/c_-^2,\qquad
f'(\infty)=2,\quad g(\infty)=-3r-2c_+.
$$
Choose $c_-$ small and $c_+$ large, so $\lambda f'+C g<0$ at both ends.

For $\lambda<\lambda_*$ use $W=s f(z)+1$. For $\lambda=\lambda_*$ use the correction
$$
W=s f(z)-\tfrac43 a s^{3/4}+K,\qquad
a=-Q'(r)/D'(r)>0
\tag{5}
$$
with $K$ so large that $W\ge1$. In either case $W$ is comparable to $1+n+s$ and globally Lipschitz on the state space. At infinity with $s$ bounded the homogeneous part has strictly negative limiting upper drift, and the extra correction, when present, decreases on nonsuccess and has bounded increments there and on successes. For $s\to\infty$, its expected increment when present is
$$
-a s^{-1/4}\{C(1-Q(z))+h(s)D(z)\}+O(s^{-3/4})
\tag{6}
$$
by (3) and the second derivative of the correction. In particular it vanishes at either limiting endpoint $z\to0,\infty$ and is bounded elsewhere.

The term $h(s)g(z)D(z)$ in (4) is nonpositive, tending to $-\infty$ at every interior limiting ratio except $r$. At the endpoints the remaining limiting drift is strictly negative. For $\lambda<\lambda_*$ and $z\to r$ the remaining limiting drift is $\lambda-\lambda_*<0$. These subsequences prove a uniformly negative drift outside a bounded set in the subcritical case.

At equality let $d=z-r$ and consider a small fixed neighborhood of $r$ with $s$ large. In (4) and (6) the linear terms in $d$ from $f'(z)(\lambda_*-Q(z))$ and $-a s^{-1/4}h(s)D(z)$ cancel up to $O(s^{-1/4}|d|)$ by (2). The $C g(z)(1-Q(z))$ term in (4) is $O(d^2)$ and $h(s)g(z)D(z)\le-b h(s)|d|^3$ for some $b>0$. Thus for finite $K_1$,
$$
\mathbb E\Delta W\le
-a C(1-\lambda_*)s^{-1/4}
-b h(s)|d|^3
+K_1\big(d^2+s^{-1/4}|d|+s^{-1/2}\big).
\tag{7}
$$
All Taylor errors from (4) are $O(s^{-1/2})$ here. The supremum over $d$ of the terms $-b h(s)|d|^3+K_1(d^2+s^{-1/4}|d|)$ is $o(s^{-1/4})$: the quadratic against half the cubic gives $O(h^{-2})$, and the linear against the other half gives $O(s^{-3/8}h^{-1/2})$. Hence (7) gives negative drift of order $s^{-1/4}$. To get a uniform drift, use $W^{5/4}$. For $u,v>0$,
$$
v^{5/4}-u^{5/4}\le\tfrac54 u^{1/4}(v-u)+K_2 u^{-3/4}(v-u)^2
$$
by scaling. The expected last term is $O((1+s^{1/2})/(1+n+s)^{3/4})=o(1)$ by Lipschitz continuity and Poisson moments. The first term has a strictly negative upper bound near the ray by (7), and away from it by the previous drift estimates. This proves a uniform negative drift outside a bounded set also at equality.

## 4. Return to an atom

The appropriate drift function shows that hitting a bounded rectangle $B$ has finite mean from any state, by summing the negative drift up to the first hit. From every point of $B$ there is a uniform positive probability of reaching $(0,1)$ within a bounded number of steps. First prescribe $I=0$ and nonsuccess with a sufficiently large arrival batch, giving estimate at least $1+C$. For non-Poisson inputs one may instead repeat this step a bounded number of times with arrivals equal to a fixed support point $b\ge1$. In that case the estimate increases by $C$ each time, so one must check that the batch can outgrow the number of successes needed to bring the estimate down. From an estimate of size $S$, the number of successive downward moves to reach $[1,M]$ is $o(S)$, since $h(s)\to\infty$ and is bounded below by one above $M$. Therefore a sufficiently large fixed number of the prescribed steps works uniformly from $B$.

Next request $I=1$ successes with no arrivals until the estimate lies in $[1,M]$. If it is below $1+\min(C/2,1/2)$, use one nonsuccess with $I=0$ and no arrivals, placing it in $[1+\min(C/2,1/2),M]$. One $I=1$ success with zero arrivals now resets it to 1 by (1). Finally drain the remaining backlog by $I=0$ successes with no arrivals; $h(1)=0$. Supply enough backlog in the first part for all requested successes. All estimated quantities and backlogs during the procedure are bounded, all requested transmissions with $I=1$ use probabilities uniformly separated from 0 and 1, and those with $I=0$ do also. Zero arrivals have positive probability since $\lambda<1$. Hence the specified finite paths have uniformly positive probability.

On a failed attempt return to $B$ and retry. The expected cost including the return on failure is uniformly finite by the bounded path lengths, the relevant input moments and the drift bound. This proves finite mean return to $(0,1)$ and almost sure access from every state. For aperiodicity, starting at $(0,1)$ request a nonsuccess with $b$ arrivals, then an $I=1$ success with zero or $b$ arrivals, returning the estimate from $1+C\le M$ to 1. Drain the backlog as above. These give return lengths $b+1$ and $2b+1$. The accessible atom is positive recurrent and aperiodic, giving total variation convergence from every state (the return class is countable, since all updates from the atom use discrete choices).

## 5. Transience above the threshold

Suppose now $\lambda>\lambda_*$ and arrivals are Poisson. Use the homogeneous function
$$
G(n,s)=n\left[1-\kappa\left(\frac{n-rs}{n+s}\right)^2\right].
$$
Take $\kappa>0$ small enough that $n/2\le G\le n$ and $G_n\ge1/2$ everywhere; this is possible by bounded derivatives of the homogeneous penalty. Also
$$
G_s=2\kappa(1+r)\,\frac{n^2(n-rs)}{(n+s)^3}.
$$
Thus the term $G_s h(s)D(z)$ in (3)–(4) is nonnegative, tending to infinity along each fixed positive finite limiting ratio except $r$ when $s\to\infty$. At $z\to r$ the remaining limiting drift is $\lambda-\lambda_*>0$. At zero the drift excluding that nonnegative term tends to $(1-\kappa r^2)\lambda>0$, and at infinity the corresponding limit is positive since $G_n\ge1/2$, $G_s$ tends to a positive number and $Q\to0$. For bounded $s$ and $n\to\infty$ the same conclusion follows from nonsuccess with probability tending to one. We have therefore proved $\mathbb E\Delta G\ge\eta>0$ outside a bounded rectangle $B'$.

Let $M_t'$ be the martingale of centered increments of $G$. The one-step bound
$$
|\Delta G|\le K(1+\xi+n^{1/4})
$$
follows by varying $s$ first at fixed $n$, then $n$: the bound on $|G_s|$ by $K(n/(n+s))^2$ compensates for large $s$, since the intermediate estimates are comparable to $s$ and $|\Delta s|\le K(1+s^{1/4})$. Derivatives in $n$ are bounded. Since $\mathbb E N_t\le N_0+\lambda t$,
$$
\mathbb E(M_t')^2\le K t(1+\sqrt{N_0}+\sqrt t).
$$
The maximal inequality on dyadic intervals implies $M_t'/t\to0$ almost surely. Starting at $N_0=m$, it also gives
$$
\mathbb P\{\exists t\ge1:\ |M_t'|>\delta(m+t)\}=O_\delta(m^{-1/2})
$$
uniformly in the initial estimate: use the maximum to $m$ and then to $2^{j+1}m$ with thresholds $\delta m$ and $\delta\,2^j m$.

Choose $\delta<\min(1/4,\eta/2)$. Up to and including entrance to $B'$, on the complementary event
$$
N_t\ge G(N_t,S_t)\ge m/2+\eta t-\delta(m+t).
$$
For high enough $m$ this excludes any entrance, with probability at least $1/2$. From $B'$ a sufficiently large Poisson arrival batch gives such a high backlog in one step with uniformly positive probability. Hence each visit to $B'$ has uniformly positive probability of being the last, by the Markov property. There are only finitely many visits almost surely. The martingale strong law and the positive drift now give $\liminf N_t/t\ge\eta$ almost surely.
