# Many divisors with no pairwise-coprime consecutive triple

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Let $f_r(n)$ count the blocks of $r$ consecutive positive divisors of $n$, in increasing order, whose members are pairwise coprime. Following [Erdős and Tenenbaum, J. Number Theory 31 (1989), p. 289, after Theorem 5 and (1.14)](https://tenenb.perso.math.cnrs.fr/PPP/div-consec.pdf#page=5), put
$$
F_r(x)=\max\{\tau(n):n\le x,\ f_r(n)\le 1\}.
$$
They ask for a precise estimate and give $F_r(x)>\log x/\log 4$ for $x\ge16$. Here is a stretched-exponential lower bound under the stronger restriction of **zero** such triples. It is not a matching asymptotic.

**Theorem.** For every $r\ge3$,
$$
\liminf_{x\to\infty}\frac{\log F_r(x)}{\sqrt{\log x}}
\ \ge\ \sqrt{0.95\log 2}.
$$
In fact the same bound holds with $\max\{\tau(n):n\le x,\ f_3(n)=0\}$ in place of $F_r(x)$. Logs are natural except where a base is specified.

**Construction.** We use only the classical power-length prime interval theorem: for all sufficiently large $z$ there is a prime in $[z-z^\theta,z]$ with $\theta=0.525$ ([Baker, Harman and Pintz, *The difference between consecutive primes, II*, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1)). The proof below gives $\sqrt{2(1-\theta)\log 2}$ for any such $\theta$ in $[1/2,1)$.

Choose $\sigma>1/(2(1-\theta))$ and $1<\delta<2\sigma(1-\theta)$. Put $\rho=2^{-\delta}<1/2$. Choose $\eta>0$ small enough that
$$
(1+\eta)\rho/(1-\rho)<1.
$$
For every $j\ge1$ set $L_j=2\lceil\sigma j\rceil+2B$, with a fixed positive integer $B$ chosen large. The $L_j$ are strictly increasing even integers. There are odd primes $p_j$ satisfying
$$
\log_2 p_j=L_j+\epsilon_j,\qquad
\rho^j\le\epsilon_j\le (1+\eta)\rho^j.
\tag{1}
$$
Indeed with $z=2^{L_j+(1+\eta)\rho^j}$ the target interval has length at least $(\eta\log 2)\,2^{L_j}\rho^j$, whose ratio to $z^\theta$ is
$$
\gg_{\eta,\theta}2^{2B(1-\theta)+(2\sigma(1-\theta)-\delta)j}.
$$
Increasing $B$ once makes this ratio at least one and $z$ beyond the prime theorem threshold for all $j$. These intervals are disjoint. The errors obey
$$
\sum_{j\ge1}\epsilon_j<1,\qquad
\sum_{j>i}\epsilon_j<\epsilon_i\quad(i\ge1).
\tag{2}
$$

Take $n_k=2^{L_k}\prod_{j=1}^k p_j$. Any pairwise-coprime triple of its divisors would have at least two odd members, say $A<B'$. Write $S,T$ for their disjoint sets of prime indices. Each odd divisor has base-two logarithm equal to an even integer (the sum of its $L_j$) plus a remainder in $[0,1)$ by (2).

If these even integers differ, $B'/A>2$. For $A>1$, the divisor $2A$ lies strictly between them and shares a factor with $A$, impossible in a pairwise-coprime consecutive triple. If $A=1$, then $B'\ge p_1>4$ and both $2$ and $4$ intervene, again impossible.

Otherwise the even integer parts are equal. By (2), the least index $i$ in $S\cup T$ must belong to $T$, since $B'>A$. Further, $T$ cannot consist only of $i$: the sum of the $L_j$ over $S$ would then have to equal $L_i$, but $S$ is empty or uses only strictly larger indices. Take any $j\in T\setminus\{i\}$. We have
$$
\log_2(B'/A)=\sum_{\ell\in T}\epsilon_\ell-\sum_{\ell\in S}\epsilon_\ell
\ge\epsilon_j+\epsilon_i-\sum_{\ell>i}\epsilon_\ell>\epsilon_j.
$$
Consequently $B'2^{L_j}/p_j$ is a divisor of $n_k$ strictly between the two odd members and still divisible by $p_i$. This contradicts pairwise coprimality and consecutiveness, whether the odd members were neighboring entries or the first and last of the triple. Thus $f_3(n_k)=0$, which also implies $f_r(n_k)=0$ for every $r\ge3$.

Finally,
$$
\log n_k=(\log 2)(\sigma k^2+O_{\sigma,B}(k)),\qquad
\log\tau(n_k)=k\log 2+\log(L_k+1).
$$
For $n_k\le x<n_{k+1}$ use $n_k$ in the defining maximum and $\log x<\log n_{k+1}$ in the denominator. This gives a liminf of at least $\sqrt{(\log 2)/\sigma}$. Let $\sigma$ decrease to $1/(2(1-\theta))$ to conclude.
