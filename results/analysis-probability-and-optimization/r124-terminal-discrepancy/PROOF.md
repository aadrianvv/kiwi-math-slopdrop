# From expected prefix discrepancy to small terminal failure probabilities

**Research draft, 12 December 2026.** Proposed proof, without formal verification or external review.

[Wengiel, Question 3](https://arxiv.org/abs/2610.34410v1) asks for a comparison between two measures of online discrepancy. Arrivals $V$ are independent with a common distribution. Each has a uniform $s$-subset of $[n]$ as support. On this support the entries are either all $+1$ (binary model) or independent fair signs (signed model). After seeing each arrival, choose its sign immediately and add the resulting vector to a running sum $X$, starting at zero. Put
$$
P(H)=\inf_{\text{online rules}}\mathbb E\max_{t\le H}\|X_t\|_\infty.
$$

**Theorem.** For either model and every fixed $s\ge2$, for large $n$ and $e^{-n}\le\delta\le n^{-1}$, there is a single online rule depending on $n,s,\delta$ with
$$
\sup_{t\ge0}\Pr\{\|X_t\|_\infty>C_sP(\lceil1/\delta\rceil)\}\le\delta.
$$
This answers Question 3 affirmatively. The proof uses Wengiel's existing polynomial failure bound only for $\delta$ above a fixed inverse polynomial. The argument for smaller $\delta$ is self-contained. For $s=1$ alternating signs separately at each coordinate suffices.

Together with Wengiel's Corollary 1, Proposition 1 and Remark 5 this gives the sharp terminal radius
$$
\Theta\left(\log\log n+(\log(1/\delta)/\log n)^{1/3}\right)
$$
for pairs in the stated range. For larger fixed $s$ the comparison does not determine the unknown prefix exponent. A final corollary gives the two-sided comparison for arbitrarily small failure probabilities and proves $P(H^2)\lesssim_s P(H)$ for every $H\ge n$.

## Overview

Take a short segment of an algorithm with small expected maximum over $H$ steps. Starting from a suitable simulated past makes the probability of a large excursion in this segment at most its length times $O(1/H)$. Its signed increments give a virtual trajectory. Whenever we disagree with a virtual sign we change the difference between actual and virtual sums by twice a signed arrival.

We use these changes to bring the difference down to constant size. The key is that on any long stretch with no disagreement the bounded virtual trajectory forces enough useful directions, regardless of how its signs were chosen. One unsuccessful segment is harmless for the actual norm. Two consecutive unsuccessful segments are rare enough to pay for a slower recovery procedure. All lengths used for recovery are polynomial in $n$.

Constants below may depend on fixed $s$. We use $n^{O_s(1)}$ for polynomial bounds whose exponents depend only on $s$.

## Short virtual runs

Set $H=\lceil 1/\delta\rceil$, $R=\lceil4P(H)\rceil$. There is an optimal deterministic rule by finiteness. Also $1\le P(H)\le n^{O_s(1)}$ by alternating separately on each distinct arrival type. All polynomial bounds below on lengths and costs use this uniform upper bound, so they are independent of $\delta$.

Fix a polynomial length $W$ to be specified, and assume $H\ge 2W$. Let $\tau$ be the first time the optimal run exceeds $R$, with $\tau=\infty$ if it never does. Markov gives $\Pr(\tau>H)\ge3/4$. For some deterministic time $0\le j\le H-W$ and some history alive at $j$, the conditional probability of $\tau\le j+W$ is at most $4W/H$. Indeed
$$
\sum_{j=0}^{H-W}\Pr(j<\tau\le j+W)\le W
$$
and each survival probability is at least $3/4$. Fix such a history. On fresh arrivals continue the optimal rule from it. Write $v$ for each virtually signed arrival and $Z$ for their sum **from the start of this segment**, so $Z_0=0$. Stop the segment immediately after the first original threshold violation, or after $W$ steps. We have $\|Z\|_\infty\le2R+1$ throughout, including a possible violation step. The violation probability is at most $4W/H$ conditional on every actual starting history.

## Useful stretches

Take $m=\lceil n^{2s+8}\rceil$. A block of $m$ arrivals is regular if each possible arrival type occurs between half and twice its expected number. Each type has probability at least $2^{-s}n^{-s}$, so Chernoff and a union bound give irregularity probability at most $e^{-n^2}$ for large $n$. On a regular block each coordinate appears between $sm/(2n)$ and $2sm/n$ times, and any pair appears at most $2s(s-1)m/(n(n-1))$ times.

There is $c_s>0$ such that on every regular block, for all real vectors $g$,
$$
\sum |g\cdot v|\ge c_s m\|g\|_1/n. \tag{1}
$$
Indeed, for the signed law the expectation of the absolute projection dominates the mean absolute value of a uniformly chosen supported coefficient, by averaging its sign. For the binary law put $D=\mathbb E|g\cdot V|$ and $\bar g=n^{-1}\sum g_i$. Then $s|\bar g|\le D$. Couple two uniform supports by using $s-1$ common indices and two distinct remaining indices $i,j$, all uniformly chosen without replacement. Thus $\mathbb E|g_i-g_j|\le2D$, so $n^{-1}\sum|g_i-\bar g|\le2D$ by Jensen. The empirical lower count gives (1) in either case.

On any completed regular block of a virtual run,
$$
\left\|\sum v\right\|_\infty\le 4R+2.
$$
Consequently, for each fixed $g$, $\sum g\cdot v$ has absolute value at most $(4R+2)\|g\|_1$, which is negligible compared with (1) for nonzero $g$. Here one can use $R\le 4\cdot 2^s n^s+1$.

A second consequence is useful. Fix an index $i$, a desired increment sign at $i$, and a set of at most $\rho n$ other forbidden indices. At least one arrival in the block touches $i$ with that virtual sign and avoids all forbidden indices. Indeed at least $sm/(4n)-(2R+1)$ touches have the desired sign. The number touching any forbidden index too is at most $2s(s-1)m\rho/(n-1)$. Choose $\rho>0$ sufficiently small depending only on $s$.

## Correcting an initial sum

Within a virtual run put $y=X-Z$. Following the virtual sign leaves $y$ unchanged, and reversing it replaces $y$ by $y-2v$. We always use at most one reversal per block of length $m$, deciding from the current arrival. Below, a successful run has $W$ steps, no threshold violation, and every block regular. On a violation we stop immediately, following the virtual sign on that step. We also stop upon detecting an irregular block at its end. These stops count as failures.

We prove the following two guarantees. For any fixed finite list of starting constants $D$ we can use a common polynomial $W$.

* For any fixed constant $D$, starting with $\|X\|_\infty\le D(R+1)$, the actual norm stays at most $C(D,s)(R+1)$ even if the run fails. Success ends with $\|X\|_\infty\le D_0(R+1)$ for a constant $D_0$ independent of $D$.
* Starting with $\|X\|_1\le K n$ for a fixed sufficiently large $K=K(s)$, the same success conclusion holds. In this case only a polynomial bound on all intermediate norms is needed.

### Dense discrepancies

For the first guarantee let $B=\lceil D(R+1)\rceil$, $\Phi=\sum_i\cosh(\lambda y_i)$, $g_i=\sinh(\lambda y_i)$, where $\lambda>0$ is a small constant depending only on $s$. Initially $\Phi\le n e^{\lambda B}$. We first reduce to $\Phi\le 2n$, keeping $\|y\|_\infty\le B+C$ for a fixed large integer $C=C(s)$. At the start of each block with $\Phi>2n$ use one of the following instructions.

If $\max |y_i|<B+C-1$, reverse the first sign which decreases $\Phi$ by at least $c\lambda\Phi/n$ for a small fixed $c>0$. If none occurs, leave the block unchanged. To see that one occurs on a regular completed block, evaluate all changes at the fixed initial $y$. For the support $I$ of the arrival,
$$
\Phi(y-2v)-\Phi(y)
=(\cosh(2\lambda)-1)\sum_{i\in I}\cosh(\lambda y_i)-\sinh(2\lambda)g\cdot v.
$$
On just the arrivals with $g\cdot v>0$, the sum of the first terms is at most $2sm(\cosh(2\lambda)-1)\Phi/n$. By (1) and bounded virtual displacement the positive projections sum to at least $c_s m\|g\|_1/(3n)$. Since $\|g\|_1\ge\Phi-n\ge\Phi/2$, the summed change is at most $-c\lambda m\Phi/n$ for small enough $\lambda$ and then small enough $c$. This proves existence. Integrality keeps the new maximum at most $B+C$.

Otherwise take $i$ of maximum magnitude and seek a virtual sign agreeing with $y_i$ there, avoiding every other index of magnitude above $B+C/2$. By monotonicity of $\Phi$ so far there are at most $2ne^{-\lambda C/2}\le\rho n$ forbidden indices. Reverse only on the first such arrival. This moves $i$ inward by two and leaves every other affected magnitude at most $B+C/2+2$. It also decreases $\Phi$ by at least $c\lambda\Phi/n$, after decreasing $c$ if necessary. Indeed the decrease at $i$ is $2\sinh(\lambda)\sinh(\lambda(|y_i|-1))$, bounded below by a positive constant times $\lambda e^{\lambda(B+C-2)}$, whereas all increases total at most $s e^{\lambda(B+C/2+2)}$. Choose $C$ large after fixing $\lambda$. Existence on regular blocks follows from the second consequence above.

Thus after $O_s(n(B+1))$ regular blocks $\Phi\le2n$, and $\|y\|_1\le 2n/\lambda$. The cap and monotonicity hold even in incomplete or irregular blocks.

### Sparse discrepancies

Choose $K\ge 2/\lambda$, enlarged below for recovery. Start this stage when $\|y\|_1\le Kn$, skipping the dense stage entirely for the second guarantee. Choose an integer $b$ so large that $(1+2s)K/(b-2)\le\rho$. At the start of each block, if any $|y_i|>b$, pick one such $i$. Reverse on the first arrival with virtual sign agreeing there and all other selected magnitudes at most $b-2$. Each reversal reduces $\sum_i(|y_i|-b)_+$ by at least one, so there are at most $Kn$ reversals. Thus $\|y\|_1\le (1+2s)Kn$ throughout and the forbidden set has size at most $\rho n$. Every completed regular block while correction remains permits a reversal. The maximum stays at most the larger of its starting bound and $b$.

Once $\|y\|_\infty\le b$ follow all remaining virtual signs. At success $\|X\|_\infty\le b+2R+1$, so take $D_0=b+3$. For the first guarantee we may take $C(D,s)=D+C+b+3$. There is no circular dependence here. Fix $K,b,D_0$, take $D_1=C(D_0,s)$ and $D_2=C(D_1,s)$, and choose $W$ a multiple of $m$ with enough blocks for $D=D_0,D_1$ and the sparse stage. A fixed sufficiently large polynomial in $n$ works for all $\delta$. Each run fails with conditional probability at most
$$
p=4W/H+(W/m)e^{-n^2}\le5W\delta. \tag{2}
$$

## Recovery after two failures

Use successive runs, restarting the virtual history each time. A success puts the actual sum in the $D_0(R+1)$ bound, and one failure starting there still leaves it within $D_1(R+1)$. Two consecutive failures trigger recovery, from norm at most $D_2(R+1)$. Outside recovery, including both failed runs, the norm stays at most $D_2(R+1)$.

In recovery use ordinary quadratic Greedy until $\|X\|_1\le Kn$, then try a virtual run using just the sparse stage. Success ends recovery. On failure repeat this procedure. We check that the recovery duration $J$ has conditional second moment at most $n^{O_s(1)}$, uniformly in the entry history.

Put $F=\|X\|_2^2$. Under quadratic Greedy its increment is $s-2|X\cdot V|$. The expectation bound proved for (1) gives $\mathbb E[\Delta F\mid X]\le s-2c_s\|X\|_1/n$. Also $(\Delta F)^2\le 2s^2+8s F$. Taking $K$ large enough, outside the target set both
$$
\mathbb E[\Delta F\mid X]\le-1,\qquad
\mathbb E[\Delta(F^2)\mid X]\le-F
$$
hold. For the hitting time $\sigma$, summing the stopped inequalities yields $\mathbb E\sigma\le F(0)$ and $\mathbb E\sum_{j<\sigma}F(j)\le F(0)^2$. Applying the first bound conditionally to each remaining waiting time gives $\mathbb E\sigma^2\le2F(0)^2$.

At recovery entry and after a failed sparse run $F$ is polynomially bounded, in the latter case because the run starts with $\|X\|_1\le Kn$ and takes at most $W$ steps. Thus each attempt including its Greedy wait has uniformly polynomial conditional second moment. For $p\le1/2$ the chance to start attempt $j$ is at most $2^{1-j}$. Summing the $L^2$ norms of the durations extended by zero on unstarted attempts gives the claimed bound on $J$.

## Accounting at a prescribed time

At any given step $u$ the probability of triggering recovery is at most $2Wp^2$. Indeed the first of the two failed runs began within $2W$ steps, and conditional on any such start the probability of two failures is at most $p^2$ by (2). For deterministic $t$, sum over possible entry steps $u\le t$. With $M$ the uniform conditional second moment bound, the probability of being in recovery at $t$ is at most
$$
2Wp^2\left(1+\sum_{j\ge1}\min(1,M/j^2)\right)
\le n^{O_s(1)}\delta^2.
$$
This is at most $\delta$ for $\delta\le n^{-A_s}$ with a sufficiently large fixed $A_s$, which also ensures $H\ge2W$ and $p\le1/2$. The bound outside recovery proves the theorem there.

For $n^{-A_s}<\delta\le n^{-1}$, [Wengiel, Theorem 2](https://arxiv.org/abs/2610.34410v1) with fixed $k\ge A_s$ gives a single rule with terminal bound $O_s(\log\log n)$ for fixed $s$. Proposition 1 there gives $P(H)\gtrsim\log\log n$ since $H\ge n$. This finishes the comparison.

## Corollary on squaring the horizon

For fixed $s$, uniformly for every integer $H\ge n$,
$$
P(H^2)\lesssim_s P(H).
$$
Moreover, writing $r_s(n,\delta)$ for the least terminal radius achieved by one rule at every prescribed time with failure probability at most $\delta$, we have
$$
r_s(n,\delta)\asymp_s P(\lceil 1/\delta\rceil)
\qquad(0<\delta\le n^{-1}).
$$

To see this, make two changes in the proof for input horizon $H$. Use blocks of length $m=n^{2s+8}\lceil\log H\rceil$, so the Chernoff failure bound for one block becomes at most $H^{-4}$ even at arbitrarily large horizons. Trigger recovery on **three** consecutive failed runs, adding $D_3=C(D_2,s)$ and allowing enough blocks to correct from $D_2(R+1)$ too. All lengths and the conditional second moment bound are now polynomial in $n,\log H$ by the same estimates. The probability of triggering recovery at any step is at most $3W(5W/H)^3$. Thus for some fixed $A=A(s)$ and all $H\ge n^A$, at every prescribed time the probability of exceeding $D_3(R+1)$ is at most
$$
\frac{(n\log H)^{O_s(1)}}{H^3}\le H^{-5/2}.
$$
Increasing $A$ ensures $H\ge2W$ and $5W/H\le1/2$ throughout.

Run this rule for $H^2$ steps, switching permanently to alternating separately on each arrival type after the first crossing of $D_3(R+1)$. The crossing probability is at most $H^{-1/2}$ by a union bound for the original rule. The crossing costs at most one extra unit and the subsequent additional discrepancy never exceeds $2^s n^s$. Enlarging $A$ again gives $P(H^2)\le D_3(R+1)+O_s(1)$. For $n\le H<n^A$ the claim follows from Wengiel's Corollary 3 at polynomial horizons and Proposition 1.

For $H=\lceil1/\delta\rceil\ge n^A$ the same terminal bound gives $r_s(n,\delta)\lesssim_s P(H)$. Smaller $H$ are covered by the theorem. Conversely, for $H\ge n^2$ put $h=\lceil\sqrt H\rceil$. A rule witnessing $r_s(n,\delta)$ fails at some time up to $h$ with probability at most $h\delta$. Its prefix maximum is always at most $h$, so $P(h)\le r_s(n,\delta)+h^2\delta\le r_s(n,\delta)+O(1)$. Squaring the horizon gives $P(H)\le P(h^2)\lesssim_s P(h)$, and the first arrival ensures $r_s(n,\delta)\ge1$. For $n\le H<n^2$ use Wengiel's polynomial prefix upper bound and the terminal lower bound at time $n$ in Proposition 1.
