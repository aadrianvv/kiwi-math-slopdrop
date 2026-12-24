# A power saving in the mean of Godin’s equal-order probability

[Godin’s question (2016)](https://mathoverflow.net/q/230276) concerns $P(n,n)$, the probability of equal orders for two independent uniform permutations of $n$ letters. Write $F(n)=n^2P(n,n)$. [Acan et al. (2018)](https://arxiv.org/abs/1809.10912v2) show that $F(n)$ is unbounded, disproving the conjectured constant asymptotic. [Beker (2026), Theorems 1.5–1.7](https://arxiv.org/abs/2605.15063) gives an optimal upper envelope, limits on shifted factorials and boundedness on average. The qualitative limiting law below can also be obtained by averaging Beker's Theorem 5.1 using his summable exceptional-set estimates from the proof of Theorem 1.7. Our proposed advance is an error bound for the mean, using a separate [cycle-list argument](cycles.md). The historical conjecture itself was already settled. See the [literature notes](PRIOR.md).

For each prime $p$, independently choose a random valuation $v_p$ with $\Pr(v_p\ge j)=p^{-j}$ for integers $j\ge0$. These will be the valuations of a uniform profinite integer $U$. For $r\ge0$ let $d,e$ be the orders of independent uniform permutations on $r$ letters (both one if $r=0$), and set
$$
 B(d,e)=\prod_{p:\,v_p(d)\ne v_p(e)}p^{\max(v_p(d),v_p(e))},\qquad
 f_r(a)=\Pr_{d,e}\big(B(d,e)\text{ divides }a\big).
$$
For positive integers $a$ this tests precisely $\operatorname{lcm}(a,d)=\operatorname{lcm}(a,e)$. To interpret $f_r(U-r)$ one needs the residues of a single uniform profinite integer, so in addition to the valuations take independent uniform unit parts at each prime. Equivalently, choose compatible uniform residues modulo $k!$ by adding an independent uniform multiple of $k!$ at each step from $k!$ to $(k+1)!$. Each $f_r$ has period dividing $r!$.

**Proposed theorem.** Write $P(n,n)$ and $F(n)$ as above. The normalized mean satisfies
$$
 \frac1X\sum_{n\le X} F(n)=\mathbb E F_*+O_\epsilon(X^{-1/2+\epsilon})
 \qquad(\epsilon>0).
$$
 When $n$ is uniform up to $X$, $F(n)$ converges in law and in mean (meaning convergence of first moments) to
$$
 F_* = \sum_{r\ge0} f_r(U-r),\qquad
 \mathbb E F_*=\sum_{r\ge0}\mathbb E_{d,e}\frac1{B(d,e)} <\infty.
$$
This law has unbounded support. In particular every fixed level is exceeded on a set of positive lower density.

## Averaging the small remainders

We first show that for $J$ large
$$
 \sum_{J\le r\le2J}\mathbb E_{d,e}\frac1{B(d,e)}
 \le J^{-1+o(1)}.                                                     \tag{3}
$$
Average over an independent uniform profinite integer $U$. This asks for equality after taking least common multiples with $U$. In the preparations of the cycle-list note use $X=J$ and fix $\delta=1/20$. We justify the same truncation when the tested cycles must divide $\operatorname{lcm}(U,d)$ instead of $d$.

Indeed with probability $1-O(J^{-15})$ over $U$ we have both
$$
 \prod_{p\mid U}(1-p^{-1})^{-1}\le (\log\log J)^{O(1)},\qquad
 \prod_{p\mid U}(1-p^{-3/4})^{-1}\le \exp(O(\sqrt{\log J})).
$$
For $p\le Y=(\log J)^2$ use the same deterministic bounds as in the cycle-list note. For larger primes use independence and exponential Markov. With $t=20\log J$,
$$
 \mathbb E\exp\left(t\sum_{p>Y,p\mid U}p^{-3/4}\right)
 \le \exp\left(2t\sum_{p>Y}p^{-7/4}\right)=\exp(o(1)),
$$
since $tY^{-3/4}=o(1)$. Thus the sum exceeds one with probability $O(J^{-20})$. The two divisor-sum bounds of the preparations follow by multiplying the Euler products for $U$ and $d$. This proves the claimed truncation, conditional on the opposite permutation and $U$, at total error $O(J^{-9})$ after summing over $r$.

For retained lists $D\ge J/L$ since a cycle on either side has length at least $J/L$. Apply the counting estimate (2) of the cycle-list note with $Z=J/(2L)$, dropping the condition of equal sizes to get an upper bound. The sole change is that each required power missing from a long list can now be assigned to $U$ instead of to a short cycle. All such powers are pairwise coprime across the two sides. Their joint divisibility cost for $U$ is the reciprocal of their product, exactly the factor used for witnesses among the short cycles. We may drop any truncation condition on $U$ in this upper bound. Thus $L^{\omega(D)}$ changes only to $(L+1)^{\omega(D)}$, and (3) follows by letting $\eta\downarrow0$.

## Removing all but one common long cycle

Put $I_X=[X,2X]\cap\mathbb Z$ and take $\delta=1/2$ in the cycle-list note. Let $T=\lfloor L\sqrt X\rfloor$. We claim that summed over $n\in I_X$, the total collision probability **before** multiplication by $n^2$, from outcomes without a common cycle length $n-r$ with $0\le r\le T$, is at most $X^{-3/2+o(1)}$.

After discarding the negligible truncation errors, each side has a cycle of length at least $X/L$. If one side has at least two long cycles, its long-list product is at least $X^{3/2}/L$. In a band $Z<D\le 2Z$ its weight is therefore bounded by $1/D_i$ times $2LZ/X^{3/2}$, since $D_i\le D$. Multiplying the band estimate following (2) by this factor bounds the total mass in the band by $X^{-3/2+o(1)}$. There are only $O(\log X)$ bands since $D$ is polynomially bounded. If instead each side has one long cycle, their lengths $x,y$ belong to $[n-T,n]$. When they differ, $\gcd(x,y)\le T$, so $D\ge (X-T)^2/T$. Estimate (2) again gives $X^{-3/2+o(1)}$, letting $\eta$ tend to zero in the exponent. This proves the claim.

The corresponding error in the **mean** of $F(n)$ is at most $X^{-1/2+o(1)}$. For each $0\le r\le T$ the full contribution with a shared cycle length $n-r$ is
$$
 \frac{n^2}{(n-r)^2} f_r(n-r).
$$
Indeed, a cycle of this length occurs with probability $1/(n-r)$ and the remaining permutation is uniform. These events are disjoint across $r$ since $n-T>n/2$.

## Averaging the periodic terms

Over $I_X$ the fraction of $n$ with $B(d,e)\mid n-r$ is $1/B(d,e)+O(1/X)$ uniformly in $r,d,e$. Thus
$$
 \frac1{|I_X|}\sum_{n\in I_X}\sum_{0\le r\le T} f_r(n-r)
 =\sum_{0\le r\le T}\mathbb E_{d,e}\frac1{B(d,e)}
   +O((T+1)/X)
 =\mathbb E F_*+O(X^{-1/2+o(1)}).
$$
Here (3) summed over dyadic bands bounds the omitted tail by $T^{-1+o(1)}$. In particular this average is bounded. Restoring the factors $n^2/(n-r)^2=1+O(T/X)$ therefore costs $O(T/X)$ in the mean by positivity. All estimates apply unchanged on half-open dyadic intervals, so geometric summation proves the asserted mean estimate on the initial segment.

By the same bounds, truncation to $r<R$ for any fixed $R$ costs at most $\sum_{r\ge R}\mathbb E(1/B(d,e))+o(1)$ in mean absolute error as $X\to\infty$, with $d,e$ sampled at size $r$ in each summand. The finite sum has the limiting law of the corresponding sum on uniform residues by periodicity. The limiting series converges in $L^1$ by (3). Testing against bounded Lipschitz functions and then sending $R$ to infinity proves convergence in distribution.

Finally choose any number of increasing indices starting at $r_1=2$ and taking $r_{i+1}=r_i+r_i!$. On the event $U\equiv r_k\pmod{r_k!}$, each $f_{r_i}(U-r_i)=1$ for $i\le k$. This event has positive probability. The support and lower density claims follow.
